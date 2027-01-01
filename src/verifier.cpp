#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>
#include <z3++.h>

#include "gcc-plugin.h"
#include "plugin-version.h"
#include "cp/cp-tree.h"
#include "cp/contracts.h"
#include "tree-iterator.h"
#include "diagnostic-core.h"

#include "proof.hpp"
#include "loop.hpp"

int plugin_is_GPL_compatible;

namespace {

using z3::expr;
using Bindings = std::map<tree, expr>;

enum class Mode { body, predicate, summary, proof, hypothesis };
std::set<unsigned> verified_helpers;

struct State {
    expr path;
    Bindings values;
    Mode mode = Mode::body;
    const Bindings *entry = nullptr;

    State assuming(const expr &condition) const {
        return {path && condition, values, mode, entry};
    }
};

unsigned width(tree node) {
    tree type = value_type(node);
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
    model.eval(z3::bv2int(value, !TYPE_UNSIGNED(value_type(decl))), true).is_numeral(number);
    inform(loc, "actual: %s = %s", IDENTIFIER_POINTER(DECL_NAME(decl)), number.c_str());
}

class Verifier {
    tree function;
    z3::context ctx;
    z3::solver solver{ctx};
    Bindings inputs;
    unsigned serial = 0;
    bool complete = true;
    tree recursion_measure = nullptr;
    bool is_specification = annotated(function, "spec");
    bool is_lemma_definition = annotated(function, "lemma");

    expr fresh(tree node) {
        auto name = "v" + std::to_string(++serial);
        return ctx.bv_const(name.c_str(), width(node));
    }

    void unverified(Unsupported issue) {
        auto loc = issue.location ? issue.location : DECL_SOURCE_LOCATION(function);
        complete = false;
        if (is_specification || is_lemma_definition)
            error_at(loc, "invalid proof helper: %s", issue.reason);
        else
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
        if (s.mode == Mode::summary || s.mode == Mode::hypothesis || failure.simplify().is_false())
            return;

        solver.push();
        solver.add(failure);
        auto status = solver.check();
        if (status != z3::unsat)
            complete = false;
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
        case INDIRECT_REF:
            if (target(node) == node)
                throw Unsupported{location(node), "pointer dereference"};
            return eval(target(node), s);
        case VAR_DECL:
            if (annotated(node, "ghost") && s.mode != Mode::proof && s.mode != Mode::hypothesis) {
                error_at(location(node), "ghost value escapes into runtime code");
                complete = false;
            }
            [[fallthrough]];
        case PARM_DECL:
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

    expr condition(tree spec, State &s, Mode mode, const Bindings *entry = nullptr) {
        State predicate{s.path, s.values, mode, entry};
        expr ok = truth(eval(CONTRACT_CONDITION(spec), predicate));
        s.path = predicate.path;
        return ok;
    }

    void contracts(tree fn, State &s, tree_code kind, location_t loc,
                   const expr *returned = nullptr, const Bindings *arguments = nullptr) {
        bool at_call = arguments != nullptr;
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
            auto entry = at_call ? arguments : &inputs;
            expr ok = condition(spec, s, post && at_call ? Mode::summary : Mode::predicate,
                                post ? entry : nullptr);
            if (at_call && !post)
                require(s, ok, loc, "precondition violation", spec, fn);
            else if (!at_call && post)
                require(s, ok, loc, "postcondition violation", spec);
            else
                s.path = s.path && ok;
        }
    }

    expr proof_expression(tree node, State &s) {
        State proof{s.path, s.values, Mode::proof};
        expr result = eval(node, proof);
        s.path = proof.path;
        return result;
    }

    void check_recursion(State &callee, location_t loc) {
        if (recursion_measure) {
            tree arg = CALL_EXPR_ARG(recursion_measure, 0);
            State entry{callee.path, inputs, Mode::predicate};
            expr before = eval(arg, entry);
            State next{entry.path, callee.values, Mode::predicate};
            expr after = eval(arg, next);
            callee.path = next.path;
            expr smaller = TYPE_UNSIGNED(TREE_TYPE(arg)) ? z3::ult(after, before)
                                                        : after >= 0 && after < before;
            require(callee, smaller, loc, "recursion measure does not decrease");
            return;
        }
        tree p = DECL_ARGUMENTS(function);
        if (!p)
            throw Unsupported{loc, "recursive call without a decreasing parameter"};
        expr before = inputs.at(p), after = callee.values.at(p);
        expr smaller = TYPE_UNSIGNED(TREE_TYPE(p)) ? z3::ult(after, before)
                                                  : after >= 0 && after < before;
        if (!implies(callee, smaller))
            throw Unsupported{loc, "recursive call does not provably decrease"};
    }

    expr call(tree node, State &s, bool standalone = false) {
        tree fn = get_callee_fndecl(node);
        auto range = EXPR_LOCATION_RANGE(node);
        auto loc = make_location(range.m_start, range);
        if (!fn || TREE_CODE(fn) != FUNCTION_DECL)
            throw Unsupported{loc, "indirect call"};
        if (marker(node) == Marker::old
            && (s.entry || s.mode == Mode::proof || s.mode == Mode::hypothesis)) {
            bool assume = s.mode == Mode::hypothesis || s.mode == Mode::summary;
            State entry{s.path, s.entry ? *s.entry : inputs, assume ? Mode::summary : Mode::predicate};
            expr old = eval(CALL_EXPR_ARG(node, 0), entry);
            s.path = entry.path;
            return old;
        }
        if (marker(node) != Marker::none)
            throw Unsupported{loc, "misplaced proof marker"};
        bool is_spec = annotated(fn, "spec");
        bool is_lemma = annotated(fn, "lemma");
        if ((is_spec || is_lemma) && !verified_helpers.contains(DECL_UID(fn)))
            throw Unsupported{loc, "proof helper must be verified before use"};
        if (!is_spec && (s.mode != Mode::body || is_specification || (is_lemma_definition && !is_lemma)))
            throw Unsupported{loc, "only pure specification calls are allowed here"};
        if (fn == function && !recursion_measure && !DECL_HAS_CONTRACTS_P(fn))
            throw Unsupported{loc, "recursive call"};

        tree ref = nullptr, actual = nullptr;
        Bindings args;
        int i = 0;
        for (tree p = DECL_ARGUMENTS(fn); p; p = DECL_CHAIN(p)) {
            if (i >= call_expr_nargs(node))
                throw Unsupported{loc, "missing argument"};
            width(p);
            tree arg = CALL_EXPR_ARG(node, i);
            if (TREE_CODE(TREE_TYPE(p)) == REFERENCE_TYPE) {
                if (ref || !standalone || fn == function)
                    throw Unsupported{loc, "expected a standalone call with one integer reference"};
                ref = p;
                actual = reference_argument(arg);
                if (!actual || !s.values.contains(actual) || width(actual) != width(p))
                    throw Unsupported{loc, "expected a local integer reference"};
                arg = actual;
            }
            args.emplace(p, is_lemma ? proof_expression(arg, s) : eval(arg, s));
            ++i;
        }
        if (i != call_expr_nargs(node))
            throw Unsupported{loc, "unmapped arguments"};
        State callee{s.path, args};
        if (is_spec) {
            tree body = spec_body(fn);
            if (!body)
                throw Unsupported{loc, "specification body unavailable"};
            callee.mode = s.mode == Mode::summary || s.mode == Mode::hypothesis
                ? Mode::summary : Mode::predicate;
            expr result = eval(body, callee);
            s.path = callee.path;
            return result;
        }
        contracts(fn, callee, PRECONDITION_STMT, loc, nullptr, &args);
        if (fn == function)
            check_recursion(callee, loc);
        bool is_void = VOID_TYPE_P(TREE_TYPE(node));
        expr result = is_void ? ctx.bv_val(0, 1) : fresh(node);
        if (ref) {
            expr after = fresh(ref);
            callee.values.insert_or_assign(ref, after);
            s.values.insert_or_assign(actual, after);
        }
        contracts(fn, callee, POSTCONDITION_STMT, loc, is_void ? nullptr : &result, &args);
        s.path = callee.path;
        return result;
    }

    bool implies(const State &s, const expr &condition) {
        expr failure = s.path && !condition;
        return solver.check(1, &failure) == z3::unsat;
    }

    void invariants(const Loop &loop, State &s, const char *obligation) {
        for (tree call : loop.invariants) {
            State proof{s.path, s.values, obligation ? Mode::proof : Mode::hypothesis};
            expr ok = truth(eval(CALL_EXPR_ARG(call, 0), proof));
            s.path = proof.path;
            if (obligation)
                require(s, ok, expansion_point_location(location(call)), obligation);
            else
                s.path = s.path && ok;
        }
    }

    expr affine_relations(const Loop &loop, tree counter, const State &entry, const State &state) {
        expr relations = ctx.bool_val(true);
        auto stride = loop.stride(counter);
        for (tree var : loop.modified) {
            if (var == counter || !entry.values.contains(var))
                continue;
            auto delta = loop.stride(var);
            if (!delta || !stride || (*stride != 1 && *stride != uint64_t(-1))
                || width(var) != width(counter))
                throw Unsupported{location(var), "loop needs an explicit invariant"};
            expr distance = state.values.at(counter) - entry.values.at(counter);
            expr scale = ctx.bv_val(*delta * *stride, width(var));
            expr expected = entry.values.at(var) + scale * distance;
            relations = relations && state.values.at(var) == expected;
        }
        return relations;
    }

    struct Counter {
        tree var;
        expr first;
        expr limit;
        bool up;
        bool sign;

        expr bounds(const State &state) const {
            auto ordered = [&](expr a, expr b) {
                if (!up)
                    std::swap(a, b);
                return sign ? a <= b : z3::ule(a, b);
            };
            expr current = state.values.at(var);
            return current == first || (ordered(first, current) && ordered(current, limit));
        }

        expr advances(const State &head, const State &step) const {
            expr a = head.values.at(var), b = step.values.at(var);
            if (!up)
                std::swap(a, b);
            return sign ? a < b : z3::ult(a, b);
        }
    };

    std::optional<Counter> infer_counter(const Loop &loop, State &entry, State &head) {
        tree guard = unwrap_statement(loop.guard);
        if ((loop.measure && !loop.invariants.empty())
            || (TREE_CODE(guard) != LT_EXPR && TREE_CODE(guard) != GT_EXPR))
            return {};
        tree left = TREE_OPERAND(guard, 0), right = TREE_OPERAND(guard, 1);
        tree var = target(left), bound = target(right);
        if (!loop.modified.contains(var) || !entry.values.contains(var) || width(var) != width(left)
            || loop.modified.contains(bound) || (!DECL_P(bound) && TREE_CODE(bound) != INTEGER_CST))
            return {};

        Counter counter{var, entry.values.at(var), eval(right, entry),
                        TREE_CODE(guard) == LT_EXPR, !TYPE_UNSIGNED(TREE_TYPE(left))};
        head.path = head.path && counter.bounds(head);
        if (loop.invariants.empty())
            head.path = head.path && affine_relations(loop, var, entry, head);
        return counter;
    }

    void loop(tree node, State &s) {
        if (TREE_CODE(node) == FOR_STMT)
            statement(FOR_INIT_STMT(node), s);
        Loop loop(node);
        auto loc = location(node);
        invariants(loop, s, "loop invariant fails on entry");
        State head = s;
        for (tree var : loop.modified) {
            auto it = head.values.find(var);
            if (it != head.values.end())
                it->second = fresh(var);
        }

        auto counter = infer_counter(loop, s, head);
        if (!counter && !loop.measure)
            throw Unsupported{loc, "loop needs a decreases measure"};
        invariants(loop, head, nullptr);
        expr test = truth(eval(loop.guard, head));
        State step = head.assuming(test);
        expr rank(ctx);
        if (loop.measure) {
            tree arg = CALL_EXPR_ARG(loop.measure, 0);
            rank = proof_expression(arg, step);
            if (!TYPE_UNSIGNED(TREE_TYPE(arg)))
                require(step, rank >= 0, expansion_point_location(location(loop.measure)), "negative loop measure");
        }
        for (tree stmt : loop.statements)
            statement(stmt, step);
        statement(loop.update, step);
        invariants(loop, step, "loop invariant not preserved");
        if (loop.measure) {
            tree arg = CALL_EXPR_ARG(loop.measure, 0);
            expr next = proof_expression(arg, step);
            expr smaller = TYPE_UNSIGNED(TREE_TYPE(arg)) ? z3::ult(next, rank)
                                                        : next >= 0 && next < rank;
            require(step, smaller, expansion_point_location(location(loop.measure)), "loop measure does not decrease");
        }
        if (counter && !step.path.is_false()) {
            if (!implies(step, counter->advances(head, step)))
                throw Unsupported{loc, "loop counter does not provably advance"};
            if (!implies(step, counter->bounds(step)))
                throw Unsupported{loc, "loop counter may overshoot its bound"};
            if (loop.invariants.empty()
                && !implies(step, affine_relations(loop, counter->var, s, step)))
                throw Unsupported{loc, "loop needs an explicit invariant"};
        }
        s = head.assuming(!test);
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
        case CALL_EXPR:
            if (node == recursion_measure)
                return;
            if (marker(node) == Marker::assertion) {
                expr ok = truth(proof_expression(CALL_EXPR_ARG(node, 0), s));
                require(s, ok, expansion_point_location(location(node)), "proof assertion violation");
            } else {
                call(node, s, true);
            }
            return;
        case VOID_CST:
            return;
        case FOR_STMT:
        case WHILE_STMT:
            loop(node, s);
            return;
        case BREAK_STMT:
        case CONTINUE_STMT:
            throw Unsupported{location(node), "break or continue in loop"};
        case DO_STMT:
            throw Unsupported{location(node), "loop (do-while)"};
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
            tree value = return_value(node);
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
            if (DECL_INITIAL(var)) {
                tree init = DECL_INITIAL(var);
                s.values.insert_or_assign(var, annotated(var, "ghost")
                    ? proof_expression(init, s) : eval(init, s));
            }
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
            tree var = target(TREE_OPERAND(node, 0));
            if (DECL_ARTIFICIAL(function) && TREE_CODE(node) == INIT_EXPR
                && TREE_CODE(var) == VAR_DECL && TREE_STATIC(var)) {
                eval(TREE_OPERAND(node, 1), s);
                return;
            }
            if ((TREE_CODE(var) != VAR_DECL && TREE_CODE(var) != PARM_DECL)
                || DECL_CONTEXT(var) != function || TREE_STATIC(var))
                throw Unsupported{location(node), "non-local assignment"};
            width(var);
            bool ghost = annotated(var, "ghost");
            if (ghost && TREE_CODE(node) != INIT_EXPR)
                throw Unsupported{location(node), "ghost snapshots are immutable"};
            tree rhs = TREE_OPERAND(node, 1);
            expr value = ghost ? proof_expression(rhs, s) : eval(rhs, s);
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
            auto loc = DECL_SOURCE_LOCATION(function);
            if (is_specification && (is_lemma_definition || !DECL_DECLARED_CONSTEXPR_P(function) || !spec_body(function)
                         || DECL_HAS_CONTRACTS_P(function)))
                throw Unsupported{loc, "spec requires a constexpr function with one return expression"};
            if (is_lemma_definition && (!VOID_TYPE_P(TREE_TYPE(TREE_TYPE(function))) || !DECL_HAS_CONTRACTS_P(function)))
                throw Unsupported{loc, "lemma requires a void function with a contract"};
            bool reference = false;
            for (tree p = DECL_ARGUMENTS(function); p; p = DECL_CHAIN(p)) {
                if (TREE_CODE(TREE_TYPE(p)) == REFERENCE_TYPE) {
                    if (reference || is_specification || is_lemma_definition)
                        throw Unsupported{loc, "potentially aliased reference parameters"};
                    reference = true;
                }
                inputs.emplace(p, fresh(p));
            }
            State s{ctx.bool_val(true), inputs};
            contracts(function, s, PRECONDITION_STMT, DECL_SOURCE_LOCATION(function));
            tree first = first_statement(DECL_SAVED_TREE(function));
            if (marker(first) == Marker::decreases)
                recursion_measure = first;
            statement(DECL_SAVED_TREE(function), s);
            if (!s.path.simplify().is_false()) {
                if (VOID_TYPE_P(TREE_TYPE(TREE_TYPE(function))))
                    contracts(function, s, POSTCONDITION_STMT, DECL_SOURCE_LOCATION(function));
                else if (solver.check(1, &s.path) != z3::unsat)
                    unverified({DECL_SOURCE_LOCATION(function), "possible missing return"});
            }
            if (complete && (is_specification || is_lemma_definition))
                verified_helpers.insert(DECL_UID(function));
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
    register_callback(info->base_name, PLUGIN_ATTRIBUTES, register_proof_attributes, nullptr);
    register_callback(info->base_name, PLUGIN_PRE_GENERICIZE, verify, nullptr);
    return 0;
}
