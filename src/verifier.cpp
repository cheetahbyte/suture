#include <map>
#include <string>
#include <utility>
#include <string_view>
#include <z3++.h>

#include "gcc-plugin.h"
#include "plugin-version.h"
#include "cp/cp-tree.h"
#include "cp/contracts.h"
#include "tree-iterator.h"
#include "diagnostic-core.h"

int plugin_is_GPL_compatible;

namespace {

using z3::expr;
using Bindings = std::map<tree, expr>;

enum class Mode { body, predicate, summary };

struct State {
    expr path;
    Bindings values;
    Mode mode = Mode::body;

    State assuming(const expr &condition) const {
        return {path && condition, values, mode};
    }
};

struct Unsupported {
    location_t location;
    const char *reason;
};

location_t location(tree node) {
    return DECL_P(node) ? DECL_SOURCE_LOCATION(node) : EXPR_LOCATION(node);
}

unsigned width(tree node) {
    tree type = TREE_TYPE(node);
    if (!type || (TREE_CODE(type) != INTEGER_TYPE && TREE_CODE(type) != BOOLEAN_TYPE)
        || TYPE_PRECISION(type) > 64 || TYPE_VOLATILE(type))
        throw Unsupported{location(node), "expected a non-volatile integer of at most 64 bits"};
    return TYPE_PRECISION(type);
}

const char *predicate(tree spec) {
    tree text = CONTRACT_COMMENT(spec);
    if (text && TREE_CODE(text) == ADDR_EXPR)
        text = TREE_OPERAND(text, 0);
    if (text && TREE_CODE(text) == ARRAY_REF)
        text = TREE_OPERAND(text, 0);
    if (text && TREE_CODE(text) == STRING_CST)
        return TREE_STRING_POINTER(text);
    return expr_as_string(CONTRACT_CONDITION(spec), 0);
}

expr truth(const expr &x) {
    return x != 0;
}

expr boolean(const expr &condition, unsigned bits = 1) {
    auto &ctx = condition.ctx();
    return z3::ite(condition, ctx.bv_val(1, bits), ctx.bv_val(0, bits));
}

expr convert(tree node, const expr &x) {
    unsigned from = x.get_sort().bv_size(), to = width(node);
    if (TREE_CODE(TREE_TYPE(node)) == BOOLEAN_TYPE)
        return boolean(truth(x));
    if (from > to)
        return x.extract(to - 1, 0);
    if (from == to)
        return x;
    return TYPE_UNSIGNED(TREE_TYPE(TREE_OPERAND(node, 0)))
        ? z3::zext(x, to - from) : z3::sext(x, to - from);
}

void witness(location_t loc, const z3::model &model, tree decl, const expr &value) {
    if (!DECL_NAME(decl))
        return;
    std::string number;
    model.eval(z3::bv2int(value, !TYPE_UNSIGNED(TREE_TYPE(decl))), true).is_numeral(number);
    inform(loc, "actual: %s = %s", IDENTIFIER_POINTER(DECL_NAME(decl)), number.c_str());
}

class Verifier {
    tree function;
    z3::context ctx;
    z3::solver solver{ctx};
    Bindings inputs;
    unsigned serial = 0;

    expr fresh(tree node) {
        auto name = "v" + std::to_string(++serial);
        return ctx.bv_const(name.c_str(), width(node));
    }

    void unverified(Unsupported issue) {
        auto loc = issue.location ? issue.location : DECL_SOURCE_LOCATION(function);
        warning_at(loc, 0, "unverified: %s", issue.reason);
    }

    void report_values(location_t loc, const State &s, tree spec, tree callee) {
        auto model = solver.get_model();
        if (spec && !inputs.empty()) {
            expr zero = ctx.bool_val(true);
            for (const auto &[_, x] : inputs)
                zero = zero && x == 0;
            if (solver.check(1, &zero) == z3::sat)
                model = solver.get_model();
        }

        tree fn = callee ? callee : function;
        const auto &args = callee ? s.values : inputs;
        for (tree p = DECL_ARGUMENTS(fn); p; p = DECL_CHAIN(p))
            witness(loc, model, p, args.at(p));
        if (spec && POSTCONDITION_P(spec) && POSTCONDITION_IDENTIFIER(spec)) {
            tree result = POSTCONDITION_IDENTIFIER(spec);
            witness(loc, model, result, s.values.at(result));
        }
    }

    void require(State &s, const expr &condition, location_t loc, const char *message,
                 tree spec = nullptr, tree callee = nullptr) {
        expr failure = s.path && !condition;
        s.path = s.path && condition;
        if (s.mode == Mode::summary || failure.simplify().is_false())
            return;

        solver.push();
        solver.add(failure);
        auto status = solver.check();
        if (status == z3::unknown) {
            warning_at(loc, 0, "unverified: %s (%s)", message, solver.reason_unknown().c_str());
        } else if (status == z3::sat) {
            error_at(loc, "%s", message);
            if (spec)
                inform(location(spec), "required: %s", predicate(spec));
            report_values(loc, s, spec, callee);
        }
        solver.pop();
    }

    expr arithmetic(tree_code code, tree node, State &s, expr a, expr b) {
        unsigned bits = width(node);
        bool sign = !TYPE_UNSIGNED(TREE_TYPE(node));
        if (code == TRUNC_DIV_EXPR || code == TRUNC_MOD_EXPR) {
            require(s, b != 0, location(node), "division by zero");
            if (sign)
                require(s, z3::bvsdiv_no_overflow(a, b), location(node), "signed overflow");
            if (code == TRUNC_DIV_EXPR)
                return sign ? a / b : z3::udiv(a, b);
            return sign ? z3::srem(a, b) : z3::urem(a, b);
        }

        unsigned extra = code == MULT_EXPR ? bits : 1;
        if (sign) {
            a = z3::sext(a, extra);
            b = z3::sext(b, extra);
        }
        expr full = code == PLUS_EXPR ? a + b : code == MINUS_EXPR ? a - b : a * b;
        if (!sign)
            return full;
        expr result = full.extract(bits - 1, 0);
        require(s, z3::sext(result, extra) == full, location(node), "signed overflow");
        return result;
    }

    expr conditional(tree node, State &s) {
        expr test = truth(eval(TREE_OPERAND(node, 0), s));
        State yes = s.assuming(test), no = s.assuming(!test);
        expr a(ctx), b(ctx);
        switch (TREE_CODE(node)) {
        case TRUTH_ANDIF_EXPR:
            a = boolean(truth(eval(TREE_OPERAND(node, 1), yes)), width(node));
            b = ctx.bv_val(0, width(node));
            break;
        case TRUTH_ORIF_EXPR:
            a = ctx.bv_val(1, width(node));
            b = boolean(truth(eval(TREE_OPERAND(node, 1), no)), width(node));
            break;
        default:
            a = eval(TREE_OPERAND(node, 1), yes);
            b = eval(TREE_OPERAND(node, 2), no);
        }
        s.path = yes.path || no.path;
        return z3::ite(test, a, b);
    }

    expr eval(tree node, State &s) {
        if (!node || node == error_mark_node)
            throw Unsupported{UNKNOWN_LOCATION, "missing expression"};
        auto code = TREE_CODE(node);
        if (code == CALL_EXPR)
            return call(node, s);
        unsigned bits = width(node);
        switch (code) {
        case INTEGER_CST:
            if (TREE_OVERFLOW(node))
                throw Unsupported{location(node), "overflowed constant"};
            return ctx.bv_val(static_cast<uint64_t>(TREE_INT_CST_LOW(node)), bits);
        case PARM_DECL:
        case VAR_DECL:
            if (auto i = s.values.find(node); i != s.values.end())
                return i->second;
            throw Unsupported{location(node), "uninitialized or non-local variable"};
        case NOP_EXPR:
        case CONVERT_EXPR:
        case VIEW_CONVERT_EXPR:
        case NON_LVALUE_EXPR:
        case CLEANUP_POINT_EXPR:
            return convert(node, eval(TREE_OPERAND(node, 0), s));
        case TRUTH_NOT_EXPR:
            return boolean(!truth(eval(TREE_OPERAND(node, 0), s)), bits);
        case NEGATE_EXPR:
            return arithmetic(MINUS_EXPR, node, s, ctx.bv_val(0, bits), eval(TREE_OPERAND(node, 0), s));
        case COND_EXPR:
        case TRUTH_ANDIF_EXPR:
        case TRUTH_ORIF_EXPR:
            return conditional(node, s);
        default:
            break;
        }
        if (TREE_CODE_CLASS(code) != tcc_binary && TREE_CODE_CLASS(code) != tcc_comparison)
            throw Unsupported{location(node), get_tree_code_name(code)};
        expr a = eval(TREE_OPERAND(node, 0), s);
        expr b = eval(TREE_OPERAND(node, 1), s);
        bool sign = !TYPE_UNSIGNED(TREE_TYPE(TREE_OPERAND(node, 0)));
        switch (code) {
        case EQ_EXPR: return boolean(a == b, bits);
        case NE_EXPR: return boolean(a != b, bits);
        case LT_EXPR: return boolean(sign ? a < b : z3::ult(a, b), bits);
        case LE_EXPR: return boolean(sign ? a <= b : z3::ule(a, b), bits);
        case GT_EXPR: return boolean(sign ? a > b : z3::ugt(a, b), bits);
        case GE_EXPR: return boolean(sign ? a >= b : z3::uge(a, b), bits);
        case PLUS_EXPR:
        case MINUS_EXPR:
        case MULT_EXPR:
        case TRUNC_DIV_EXPR:
        case TRUNC_MOD_EXPR:
            return arithmetic(code, node, s, a, b);
        default:
            throw Unsupported{location(node), get_tree_code_name(code)};
        }
    }

    expr condition(tree spec, State &s, Mode mode) {
        State predicate{s.path, s.values, mode};
        expr ok = truth(eval(CONTRACT_CONDITION(spec), predicate));
        s.path = predicate.path;
        return ok;
    }

    void contracts(tree fn, State &s, tree_code kind, location_t loc,
                   const expr *returned = nullptr) {
        bool at_call = fn != function;
        bool post = kind == POSTCONDITION_STMT;
        for (tree c = get_fn_contract_specifiers(fn); c; c = TREE_CHAIN(c)) {
            tree spec = CONTRACT_STATEMENT(c);
            if (TREE_CODE(spec) != kind)
                continue;
            if (post && POSTCONDITION_IDENTIFIER(spec)) {
                if (!returned)
                    throw Unsupported{loc, "missing return value"};
                s.values.insert_or_assign(POSTCONDITION_IDENTIFIER(spec), *returned);
            }
            expr ok = condition(spec, s, post && at_call ? Mode::summary : Mode::predicate);
            if (at_call && !post)
                require(s, ok, loc, "precondition violation", spec, fn);
            else if (!at_call && post)
                require(s, ok, loc, "postcondition violation", spec);
            else
                s.path = s.path && ok;
        }
    }

    expr call(tree node, State &s) {
        tree fn = get_callee_fndecl(node);
        auto range = EXPR_LOCATION_RANGE(node);
        auto loc = make_location(range.m_start, range);
        if (!fn || TREE_CODE(fn) != FUNCTION_DECL)
            throw Unsupported{loc, "indirect call"};
        if (fn == function)
            throw Unsupported{loc, "recursive call"};
        if (s.mode != Mode::body)
            throw Unsupported{loc, "call inside a contract"};

        Bindings args;
        int i = 0;
        for (tree p = DECL_ARGUMENTS(fn); p; p = DECL_CHAIN(p)) {
            if (i >= call_expr_nargs(node))
                throw Unsupported{loc, "missing argument"};
            width(p);
            args.emplace(p, eval(CALL_EXPR_ARG(node, i), s));
            ++i;
        }
        if (i != call_expr_nargs(node))
            throw Unsupported{loc, "unmapped arguments"};
        State callee{s.path, std::move(args)};
        contracts(fn, callee, PRECONDITION_STMT, loc);
        bool is_void = VOID_TYPE_P(TREE_TYPE(node));
        expr result = is_void ? ctx.bv_val(0, 1) : fresh(node);
        contracts(fn, callee, POSTCONDITION_STMT, loc, is_void ? nullptr : &result);
        s.path = callee.path;
        return result;
    }

    void branch(tree node, State &s) {
        expr test = truth(eval(IF_COND(node), s));
        State yes = s.assuming(test), no = s.assuming(!test);
        statement(THEN_CLAUSE(node), yes);
        statement(ELSE_CLAUSE(node), no);
        if (yes.path.is_false() || no.path.is_false()) {
            s = yes.path.is_false() ? std::move(no) : std::move(yes);
            return;
        }
        s.path = yes.path || no.path;
        for (const auto &[decl, a] : yes.values) {
            if (auto b = no.values.find(decl); b != no.values.end())
                s.values.insert_or_assign(decl, z3::ite(test, a, b->second));
        }
    }

    void execute(tree node, State &s) {
        switch (TREE_CODE(node)) {
        case VOID_CST:
            return;
        case FOR_STMT:
        case WHILE_STMT:
        case DO_STMT:
            throw Unsupported{location(node), "loop"};
        case ASSERTION_STMT: {
            expr ok = condition(node, s, Mode::predicate);
            require(s, ok, location(node), "contract assertion violation", node);
            return;
        }
        case STATEMENT_LIST:
            for (auto it = tsi_start(node); !tsi_end_p(it) && !s.path.is_false(); tsi_next(&it))
                statement(tsi_stmt(it), s);
            return;
        case BIND_EXPR:
            statement(BIND_EXPR_BODY(node), s);
            return;
        case CLEANUP_POINT_EXPR:
        case MUST_NOT_THROW_EXPR:
        case EXPR_STMT:
            statement(TREE_OPERAND(node, 0), s);
            return;
        case IF_STMT:
            branch(node, s);
            return;
        case RETURN_EXPR: {
            tree value = TREE_OPERAND(node, 0);
            if (value && TREE_CODE(value) == INIT_EXPR)
                value = TREE_OPERAND(value, 1);
            if (value) {
                expr result = eval(value, s);
                auto loc = EXPR_LOCATION(value) ? EXPR_LOCATION(value) : location(node);
                contracts(function, s, POSTCONDITION_STMT, loc, &result);
            } else {
                contracts(function, s, POSTCONDITION_STMT, location(node));
            }
            s.path = ctx.bool_val(false);
            return;
        }
        case DECL_EXPR: {
            tree var = DECL_EXPR_DECL(node);
            if (TREE_CODE(var) != VAR_DECL || TREE_STATIC(var) || DECL_EXTERNAL(var))
                throw Unsupported{location(node), "expected an automatic local variable"};
            width(var);
            if (DECL_INITIAL(var))
                s.values.insert_or_assign(var, eval(DECL_INITIAL(var), s));
            return;
        }
        case CONVERT_EXPR:
        case NOP_EXPR:
            if (VOID_TYPE_P(TREE_TYPE(node))) {
                statement(TREE_OPERAND(node, 0), s);
                return;
            }
            break;
        case INIT_EXPR:
        case MODIFY_EXPR:
        case PREINCREMENT_EXPR:
        case POSTINCREMENT_EXPR:
        case PREDECREMENT_EXPR:
        case POSTDECREMENT_EXPR: {
            tree var = TREE_OPERAND(node, 0);
            if (TREE_CODE(var) == VIEW_CONVERT_EXPR)
                var = TREE_OPERAND(var, 0);
            if (DECL_ARTIFICIAL(function) && TREE_CODE(node) == INIT_EXPR
                && TREE_CODE(var) == VAR_DECL && TREE_STATIC(var)) {
                eval(TREE_OPERAND(node, 1), s);
                return;
            }
            if ((TREE_CODE(var) != VAR_DECL && TREE_CODE(var) != PARM_DECL)
                || DECL_CONTEXT(var) != function || TREE_STATIC(var))
                throw Unsupported{location(node), "non-local assignment"};
            width(var);
            expr value = eval(TREE_OPERAND(node, 1), s);
            auto code = TREE_CODE(node);
            if (code != INIT_EXPR && code != MODIFY_EXPR) {
                bool inc = code == PREINCREMENT_EXPR || code == POSTINCREMENT_EXPR;
                expr old = eval(var, s);
                if (width(var) < TYPE_PRECISION(integer_type_node))
                    value = inc ? old + 1 : old - 1;
                else
                    value = arithmetic(inc ? PLUS_EXPR : MINUS_EXPR, node, s, old, value);
            }
            s.values.insert_or_assign(var, value);
            return;
        }
        default:
            break;
        }
        eval(node, s);
    }

    void statement(tree node, State &s) {
        if (!node || s.path.is_false())
            return;
        try {
            execute(node, s);
        } catch (Unsupported issue) {
            if (solver.check(1, &s.path) != z3::unsat)
                unverified(issue);
            s.path = ctx.bool_val(false);
        }
    }

public:
    explicit Verifier(tree fn) : function(fn) {}

    void run() {
        solver.set("timeout", 2000u);
        try {
            for (tree p = DECL_ARGUMENTS(function); p; p = DECL_CHAIN(p))
                inputs.emplace(p, fresh(p));
            State s{ctx.bool_val(true), inputs};
            contracts(function, s, PRECONDITION_STMT, DECL_SOURCE_LOCATION(function));
            statement(DECL_SAVED_TREE(function), s);
            if (!s.path.simplify().is_false()) {
                if (VOID_TYPE_P(TREE_TYPE(TREE_TYPE(function))))
                    contracts(function, s, POSTCONDITION_STMT, DECL_SOURCE_LOCATION(function));
                else if (solver.check(1, &s.path) != z3::unsat)
                    unverified({DECL_SOURCE_LOCATION(function), "possible missing return"});
            }
        } catch (Unsupported issue) {
            unverified(issue);
        }
    }
};

void verify(void *data, void *) {
    auto fn = static_cast<tree>(data);
    if (!DECL_SAVED_TREE(fn) || in_system_header_at(DECL_SOURCE_LOCATION(fn)))
        return;
    if (DECL_ARTIFICIAL(fn)) {
        std::string_view name = DECL_NAME(fn) ? IDENTIFIER_POINTER(DECL_NAME(fn)) : "";
        if (!name.starts_with("__static_initialization_and_destruction_"))
            return;
    }
    try {
        Verifier(fn).run();
    } catch (const std::exception &e) {
        error_at(DECL_SOURCE_LOCATION(fn), "verification failed: %s", e.what());
    }
}

}

int plugin_init(plugin_name_args *info, plugin_gcc_version *version) {
    if (!plugin_default_version_check(version, &gcc_version))
        return 1;
    register_callback(info->base_name, PLUGIN_PRE_GENERICIZE, verify, nullptr);
    return 0;
}
