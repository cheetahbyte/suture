#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iomanip>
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

#include "diagnostic.h"
#include "proof.hpp"
#include "summary.hpp"
#include "values.hpp"
#include "loop.hpp"

int plugin_is_GPL_compatible;

namespace {

using z3::expr;
using Bindings = std::map<tree, expr>;

enum class Mode { body, predicate, summary, proof, hypothesis };
std::set<unsigned> verified_helpers, returning_guards;

bool checks_first_argument(tree fn) {
    auto p = DECL_ARGUMENTS(fn);
    if (!p || TREE_CODE(TREE_TYPE(p)) != BOOLEAN_TYPE || !VOID_TYPE_P(TREE_TYPE(TREE_TYPE(fn))))
        return false;
    tree stmt = first_statement(DECL_SAVED_TREE(fn));
    if (!stmt || TREE_CODE(stmt) != IF_STMT)
        return false;
    tree test = unwrap_statement(IF_COND(stmt));
    if (!test || TREE_CODE(test) != TRUTH_NOT_EXPR || target(TREE_OPERAND(test, 0)) != p)
        return false;
    tree body = THEN_CLAUSE(stmt);
    if (!body)
        return false;
    if (TREE_CODE(body) == STATEMENT_LIST) {
        for (auto it = tsi_start(body); !tsi_end_p(it); tsi_next(&it)) {
            tree item = unwrap_statement(tsi_stmt(it));
            if (!item || TREE_CODE(item) != CALL_EXPR)
                return false;
        }
        auto last = tsi_last(body);
        if (tsi_end_p(last))
            return false;
        body = tsi_stmt(last);
    }
    tree call = unwrap_statement(body);
    if (!call || TREE_CODE(call) != CALL_EXPR)
        return false;
    tree callee = get_callee_fndecl(call);
    return callee && TREE_THIS_VOLATILE(callee);
}

struct State {
    expr path;
    Bindings values;
    Mode mode = Mode::body;
    const Bindings *entry = nullptr;

    State assuming(const expr &condition) const {
        return {path && condition, values, mode, entry};
    }
};

unsigned offset(tree field) {
    unsigned bits = 0;
    for (tree f = TYPE_FIELDS(DECL_CONTEXT(field)); f; f = DECL_CHAIN(f)) {
        if (f == field) return bits;
        if (TREE_CODE(f) == FIELD_DECL) bits += width(f);
    }
    throw Unsupported{location(field), "unknown member"};
}

expr write_field(const expr &old, tree field, expr value) {
    unsigned lo = offset(field), hi = lo + width(field);
    unsigned size = old.get_sort().bv_size();
    if (hi > size || value.get_sort().bv_size() != width(field))
        throw Unsupported{location(field), "member layout mismatch"};
    if (lo) value = z3::concat(value, old.extract(lo - 1, 0));
    if (hi < size) value = z3::concat(old.extract(size - 1, hi), value);
    return value.simplify();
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
    tree type = value_type(decl);
    if (value.is_seq()) {
        inform(loc, "actual: length of %s = %s", IDENTIFIER_POINTER(DECL_NAME(decl)),
               model.eval(value.length(), true).to_string().c_str());
        return;
    }
    if (expected_type(type)) {
        Expected layout(type, loc);
        bool ok = model.eval(layout.valid(value), true).is_true();
        inform(loc, "actual: %s.%s = %s", IDENTIFIER_POINTER(DECL_NAME(decl)), ok ? "value" : "error",
               model.eval(layout.payload(value, ok), true).to_string().c_str());
        return;
    }
    type = modeled_type(decl);
    if (TREE_CODE(type) == RECORD_TYPE) {
        if (standard(TYPE_MAIN_VARIANT(type), "array"))
            return;
        for (tree field = TYPE_FIELDS(type); field; field = DECL_CHAIN(field)) {
            if (TREE_CODE(field) != FIELD_DECL)
                continue;
            unsigned lo = offset(field);
            witness(loc, model, field, value.extract(lo + width(field) - 1, lo));
        }
        return;
    }
    model.eval(z3::bv2int(value, !TYPE_UNSIGNED(type)), true).is_numeral(number);
    if (TREE_CODE(type) == ENUMERAL_TYPE) {
        for (tree item = TYPE_VALUES(type); item; item = TREE_CHAIN(item)) {
            tree c = TREE_VALUE(item);
            if (TREE_CODE(c) == CONST_DECL)
                c = DECL_INITIAL(c);
            if (c && TREE_PURPOSE(item) && TREE_CODE(TREE_PURPOSE(item)) == IDENTIFIER_NODE &&
                TREE_CODE(c) == INTEGER_CST && tree_fits_shwi_p(c) &&
                std::to_string(tree_to_shwi(c)) == number) {
                number += " (" + std::string(IDENTIFIER_POINTER(TREE_PURPOSE(item))) + ")";
                break;
            }
        }
    }
    inform(loc, "actual: %s = %s", IDENTIFIER_POINTER(DECL_NAME(decl)), number.c_str());
}

class Verifier {
    tree function;
    z3::context ctx;
    z3::solver solver{ctx};
    Bindings inputs;
    unsigned serial = 0;
    std::map<tree, tree> ranges, constant_rows;
    unsigned violations = 0;
    std::set<std::string> reasons;
    unsigned obligations = 0;
    std::vector<std::pair<expr, expr>> returns;
    bool complete = true;
    tree recursion_measure = nullptr;
    bool is_specification = annotated(function, "spec");
    bool is_lemma_definition = annotated(function, "lemma");

    expr fresh(tree node) {
        auto name = "v" + std::to_string(++serial);
        if (string_view_type(value_type(node)))
            return ctx.constant(name.c_str(), byte_sequence(ctx));
        return ctx.bv_const(name.c_str(), width(node));
    }

    void unverified(Unsupported issue) {
        auto loc = issue.location && !in_system_header_at(issue.location) ? issue.location
                                                                          : DECL_SOURCE_LOCATION(function);
        complete = false;
        if (!reasons.insert(issue.reason).second)
            return;
        if (indexing)
            return;
        if (is_specification || is_lemma_definition)
            error_at(loc, "invalid proof helper: %s", issue.reason.c_str());
        else
            diagnostic(loc, ("unverified: " + std::string(issue.reason)).c_str(), false);
    }

    void report_values(location_t loc, const State &s, tree spec, tree callee) {
        auto model = solver.get_model();
        if (spec && !inputs.empty()) {
            expr zero = ctx.bool_val(true);
            for (const auto &[_, x] : inputs)
                zero = zero && (x.is_seq() ? x.length() == 0 : x == 0);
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
        ++obligations;
        expr failure = s.path && !condition;
        s.path = (s.path && condition).simplify();
        if (s.mode == Mode::summary || s.mode == Mode::hypothesis || failure.simplify().is_false())
            return;

        solver.push();
        solver.add(failure);
        auto status = solver.check();
        if (status != z3::unsat)
            complete = false;
        if (status == z3::unknown) {
            unverified({loc, "solver unknown"});
        } else if (status == z3::sat) {
            ++violations;
            diagnostic(loc, message, true);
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
        default: a = eval(TREE_OPERAND(node, 1), yes); b = eval(TREE_OPERAND(node, 2), no);
        }
        s.path = yes.path || no.path;
        return z3::ite(test, a, b);
    }

    expr find_row(tree node, State &s) {
        auto data = elements(CALL_EXPR_ARG(node, 1));
        tree projection = target(CALL_EXPR_ARG(node, 3));
        if (TREE_CODE(projection) != PTRMEM_CST)
            throw Unsupported{location(node), "range projection"};
        tree field = PTRMEM_CST_MEMBER(projection);
        tree type = TYPE_MAIN_VARIANT(DECL_CONTEXT(field));
        if (tables.contains(type) && tables.at(type) != data)
            throw Unsupported{location(node), "ambiguous lookup table"};
        tables[type] = data;
        expr key = eval(object(CALL_EXPR_ARG(node, 2)), s);
        expr index = ctx.bv_val(0, 64);
        for (unsigned i = CONSTRUCTOR_NELTS(data); i; --i) {
            expr match = key == eval(column(element(data, i - 1), field), s);
            index = z3::ite(match, ctx.bv_val(i, 64), index);
        }
        return index;
    }

    expr lookup(tree member, State &s, tree needle = nullptr) {
        tree field = TREE_OPERAND(member, 1);
        tree base = object(TREE_OPERAND(member, 0));
        expr index = eval(base, s);
        tree type = TYPE_MAIN_VARIANT(DECL_CONTEXT(field));
        if (!tables.contains(type))
            throw Unsupported{location(member), "unknown constant table"};
        tree rows = tables.at(type);
        expr value = ctx.bv_val(0, needle ? 1 : width(member));
        expr key = needle ? eval(object(needle), s) : value;
        for (unsigned i = 0; i < CONSTRUCTOR_NELTS(rows); ++i) {
            tree cell = column(element(rows, i), field);
            expr selected(ctx);
            if (needle) {
                tree count = element(element(cell, 1), 0);
                if (!tree_fits_uhwi_p(count))
                    throw Unsupported{location(member), "dynamic span length"};
                expr found = ctx.bool_val(false);
                if (tree_to_uhwi(count)) {
                    tree items = elements(element(cell, 0));
                    for (unsigned j = 0; j < tree_to_uhwi(count); ++j)
                        found = found || key == eval(element(items, j), s);
                }
                selected = boolean(found);
            } else {
                selected = eval(cell, s);
            }
            value = z3::ite(index == ctx.bv_val(i + 1, 64), selected, value);
        }
        return value;
    }

    expr literal_view(tree init, State &s) {
        tree text = nullptr, length = nullptr;
        if (TREE_CODE(init) == CONSTRUCTOR) {
            if (!CONSTRUCTOR_NELTS(init))
                return z3::empty(byte_sequence(ctx));
            length = element(init, 0);
            text = object(element(init, 1));
        } else if (TREE_CODE(init) == AGGR_INIT_EXPR) {
            int n = aggr_init_expr_nargs(init);
            if (n == 1)
                return z3::empty(byte_sequence(ctx));
            text = object(AGGR_INIT_EXPR_ARG(init, 1));
            if (n == 3)
                length = AGGR_INIT_EXPR_ARG(init, 2);
        }
        if (length && integer_zerop(length))
            return z3::empty(byte_sequence(ctx));
        if (text && TREE_CODE(text) == ARRAY_REF && integer_zerop(TREE_OPERAND(text, 1)))
            text = TREE_OPERAND(text, 0);
        if (!text || TREE_CODE(text) != STRING_CST)
            throw Unsupported{location(init), "std::string_view from non-literal storage"};
        unsigned size = TREE_STRING_LENGTH(text);
        const char *bytes = TREE_STRING_POINTER(text);
        if (length) {
            auto n = eval(length, s).simplify();
            uint64_t count;
            if (!n.is_numeral_u64(count) || count > size)
                throw Unsupported{location(init), "invalid or symbolic std::string_view length"};
            size = count;
        } else {
            size = strnlen(bytes, size);
        }
        expr result = z3::empty(byte_sequence(ctx));
        for (unsigned i = 0; i < size; ++i)
            result = z3::concat(
                result, ctx.bv_val(static_cast<unsigned>(static_cast<unsigned char>(bytes[i])), 8).unit());
        return result.simplify();
    }

    expr expected_init(tree node, State &s, tree type) {
        bool unexpected = unexpected_type(type);
        tree init = TREE_CODE(node) == TARGET_EXPR ? TARGET_EXPR_INITIAL(node) : node;
        if (TREE_CODE(init) == COMPOUND_EXPR)
            init = TREE_OPERAND(init, 0);
        bool direct = node == init && TREE_CODE(init) == CALL_EXPR;
        if (!direct && TREE_CODE(init) != CONSTRUCTOR && TREE_CODE(init) != AGGR_INIT_EXPR)
            return eval(init, s);
        auto argument = [&](int i) {
            return object(direct ? CALL_EXPR_ARG(init, i) : AGGR_INIT_EXPR_ARG(init, i));
        };
        if (unexpected) {
            tree arg = TREE_CODE(init) == CONSTRUCTOR ? element(init, 0) : argument(1);
            return resize_bits(eval(arg, s), type_width(type, location(node), "unexpected"),
                               !TYPE_UNSIGNED(TREE_TYPE(arg)));
        }
        Expected layout(type, location(node));
        if (TREE_CODE(init) == CONSTRUCTOR) {
            if (!CONSTRUCTOR_NELTS(init))
                return layout.pack(true, ctx.bv_val(0, 1));
            tree storage = element(init, 0);
            tree tag = element(init, 1);
            if (TREE_CODE(tag) != INTEGER_CST)
                throw Unsupported{location(node), "symbolic std::expected discriminator"};
            bool ok = !integer_zerop(tag);
            if (ok && !layout.values)
                return layout.pack(true, ctx.bv_val(0, 1));
            return layout.pack(ok, eval(element(storage, 0), s));
        }
        int count = direct ? call_expr_nargs(init) : aggr_init_expr_nargs(init);
        if (count == 1)
            return layout.pack(true, ctx.bv_val(0, 1));
        tree arg = argument(1);
        bool ok = !unexpected_type(TREE_TYPE(arg));
        if (count == 3 && standard(TREE_TYPE(arg), "unexpect_t")) {
            arg = argument(2);
            ok = false;
        } else if (count != 2) {
            throw Unsupported{location(node), "std::expected constructor"};
        }
        auto data = eval(arg, s);
        if (expected_type(value_type(arg))) {
            if (!same_type_p(TYPE_MAIN_VARIANT(type), TYPE_MAIN_VARIANT(value_type(arg))))
                throw Unsupported{location(node), "conversion between expected specializations"};
            return data;
        }
        auto source = value_type(arg);
        if (unexpected_type(source))
            source = type_argument(source, 0);
        return layout.pack(ok, resize_bits(data, layout.slot(), !TYPE_UNSIGNED(source)));
    }

    expr compare_expected(tree left, tree right, State &s) {
        auto type = value_type(left);
        auto other = value_type(right);
        Expected layout(type, location(left));
        expr a = eval(left, s), b = eval(right, s);
        auto equal = [&](bool success, expr rhs, tree rhs_type) {
            tree lhs_type = type_argument(type, success ? 0 : 1);
            if (VOID_TYPE_P(lhs_type))
                return ctx.bool_val(true);
            if (TREE_CODE(lhs_type) == RECORD_TYPE || TREE_CODE(rhs_type) == RECORD_TYPE) {
                bool structural = false;
                for (tree f = TREE_CODE(lhs_type) == RECORD_TYPE ? TYPE_FIELDS(lhs_type) : nullptr; f;
                     f = DECL_CHAIN(f))
                    if (TREE_CODE(f) == FUNCTION_DECL && DECL_DEFAULTED_FN(f) &&
                        identifier(f) == "operator==")
                        structural = true;
                if (!structural || !same_type_p(TYPE_MAIN_VARIANT(lhs_type), TYPE_MAIN_VARIANT(rhs_type)))
                    throw Unsupported{location(left),
                                      "user-defined equality for expected payload " + type_name_of(lhs_type)};
            }
            auto lhs = layout.payload(a, success);
            unsigned bits = std::max(lhs.get_sort().bv_size(), rhs.get_sort().bv_size());
            return resize_bits(lhs, bits, !TYPE_UNSIGNED(lhs_type)) ==
                   resize_bits(rhs, bits, !TYPE_UNSIGNED(rhs_type));
        };
        if (expected_type(other)) {
            Expected second(other, location(right));
            return boolean((layout.valid(a) == second.valid(b)) &&
                           z3::ite(layout.valid(a),
                                   equal(true, second.payload(b, true), type_argument(other, 0)),
                                   equal(false, second.payload(b, false), type_argument(other, 1))));
        }
        if (unexpected_type(other))
            return boolean(!layout.valid(a) && equal(false, b, type_argument(other, 0)));
        return boolean(layout.valid(a) && equal(true, b, other));
    }

    expr at(tree array, tree offset, State &s) {
        tree data = elements(array);
        expr index = eval(offset, s);
        unsigned size = CONSTRUCTOR_NELTS(data);
        if (!size)
            throw Unsupported{location(array), "empty array"};
        require(s, z3::ult(index, (int)size), location(offset), "array index out of bounds");
        expr result = eval(element(data, 0), s);
        for (unsigned i = 1; i < size; ++i)
            result = z3::ite(index == (int)i, eval(element(data, i), s), result);
        return result;
    }

    expr eval(tree node, State &s) {
        if (!node || node == error_mark_node)
            throw Unsupported{UNKNOWN_LOCATION, "missing expression"};
        auto code = TREE_CODE(node);
        tree type = code == AGGR_INIT_EXPR ? TREE_TYPE(AGGR_INIT_EXPR_SLOT(node)) : TREE_TYPE(node);
        if ((code == TARGET_EXPR || code == COMPOUND_EXPR || code == CONSTRUCTOR || code == AGGR_INIT_EXPR) &&
            (expected_type(type) || unexpected_type(type)))
            return expected_init(node, s, type);
        if (string_view_type(type)) {
            if (code == COMPOUND_EXPR && TREE_CODE(TREE_OPERAND(node, 0)) == TARGET_EXPR)
                return eval(TREE_OPERAND(node, 0), s);
            if (code == CONSTRUCTOR || code == AGGR_INIT_EXPR)
                return literal_view(node, s);
            if (code == VIEW_CONVERT_EXPR || code == NOP_EXPR || code == CLEANUP_POINT_EXPR)
                return eval(TREE_OPERAND(node, 0), s);
            if (s.values.contains(node) &&
                !(code == VAR_DECL && annotated(node, "ghost") && s.mode == Mode::body))
                return s.values.at(node);
            if (code == INDIRECT_REF && TREE_CODE(type) == RECORD_TYPE && s.values.contains(object(node)))
                return s.values.at(object(node));

            if (code == VAR_DECL && DECL_DECLARED_CONSTEXPR_P(node) && DECL_INITIAL(node))
                return eval(DECL_INITIAL(node), s);
        }
        if (code == COMPOUND_EXPR && TREE_CODE(TREE_OPERAND(node, 0)) == TARGET_EXPR &&
            TARGET_EXPR_SLOT(TREE_OPERAND(node, 0)) == TREE_OPERAND(node, 1))
            return eval(TREE_OPERAND(node, 0), s);
        if (code == TARGET_EXPR)
            return eval(TARGET_EXPR_INITIAL(node), s);
        if (code == AGGR_INIT_EXPR) {
            tree fn = object(AGGR_INIT_EXPR_FN(node));
            std::vector<tree> args;
            for (int i = 0; i < aggr_init_expr_nargs(node); ++i)
                args.push_back(AGGR_INIT_EXPR_ARG(node, i));
            return call(build_call_expr_loc_array(location(node), fn, args.size(), args.data()), s);
        }
        if (code == CALL_EXPR)
            return call(node, s);
        if (code == VAR_DECL && DECL_DECLARED_CONSTEXPR_P(node) && DECL_INITIAL(node) &&
            TREE_CODE(DECL_INITIAL(node)) == INTEGER_CST)
            return eval(DECL_INITIAL(node), s);
        if (code == INDIRECT_REF && ranges.contains(object(node)) && s.values.contains(object(node)))
            return s.values.at(object(node));
        if (code == ARRAY_REF)
            return at(TREE_OPERAND(node, 0), TREE_OPERAND(node, 1), s);
        if (code == INDIRECT_REF && TREE_CODE(object(node)) == CALL_EXPR)
            return eval(object(node), s);
        if (code == VAR_DECL && s.values.contains(node) && table_type(node))
            return s.values.at(node);
        if (code == COMPONENT_REF && constant_rows.contains(object(TREE_OPERAND(node,0)))) {
            auto row = constant_rows.at(object(TREE_OPERAND(node,0)));
            return eval(column(row, TREE_OPERAND(node,1)),s);
        }
        if (code == COMPONENT_REF && tables.contains(TYPE_MAIN_VARIANT(DECL_CONTEXT(TREE_OPERAND(node, 1)))))
            return lookup(node, s);
        if (table_type(node) && TREE_CODE(TREE_TYPE(node)) == REFERENCE_TYPE &&
            TREE_CODE(object(node)) == CALL_EXPR)
            return eval(object(node), s);
        if (table_type(node) && tables.contains(table_type(node))) {
            if (code == INTEGER_CST && integer_zerop(node))
                return ctx.bv_val(0, 64);
            if (code == COND_EXPR)
                return conditional(node, s);
            if (object(node) != node)
                return eval(object(node), s);
        }
        unsigned bits = width(node);
        switch (code) {
        case CONSTRUCTOR: {
            if (TREE_CODE(TREE_TYPE(node)) != RECORD_TYPE)
                throw Unsupported{location(node), "aggregate initialization"};
            expr result = ctx.bv_val(0, bits);
            unsigned i;
            tree field, item;
            FOR_EACH_CONSTRUCTOR_ELT(CONSTRUCTOR_ELTS(node), i, field, item) {
                if (!field || TREE_CODE(field) != FIELD_DECL)
                    throw Unsupported{location(node), "aggregate field"};
                expr value = eval(item, s);
                result = write_field(result, field, value);
            }
            return result;
        }
        case CONST_DECL:
            return eval(DECL_INITIAL(node), s);
        case COMPONENT_REF: {
            tree field = TREE_OPERAND(node, 1);
            tree base = object(TREE_OPERAND(node, 0));
            if (s.values.contains(base)) {
                unsigned lo = offset(field);
                return s.values.at(base).extract(lo + bits - 1, lo);
            }
            throw Unsupported{location(node), "member access"};
        }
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
                ++violations;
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
            expr smaller =
                TYPE_UNSIGNED(TREE_TYPE(arg)) ? z3::ult(after, before) : after >= 0 && after < before;
            require(callee, smaller, loc, "recursion measure does not decrease");
            return;
        }
        tree p = DECL_ARGUMENTS(function);
        if (!p)
            throw Unsupported{loc, "recursive call without a decreasing parameter"};
        expr before = inputs.at(p), after = callee.values.at(p);
        expr smaller = TYPE_UNSIGNED(TREE_TYPE(p)) ? z3::ult(after, before) : after >= 0 && after < before;
        if (!implies(callee, smaller))
            throw Unsupported{loc, "recursive call does not provably decrease"};
    }

    expr instantiate(tree fn, const Bindings &args, const std::string &text) {
        auto formula = ctx.parse_string(text.c_str());
        expr value = formula[0].arg(1);
        z3::expr_vector from(ctx), to(ctx);
        unsigned i = 0;
        for (tree p = DECL_ARGUMENTS(fn); p; p = DECL_CHAIN(p)) {
            auto name = "v" + std::to_string(++i);
            from.push_back(ctx.constant(name.c_str(), args.at(p).get_sort()));
            to.push_back(args.at(p));
        }
        return value.substitute(from, to);
    }

    expr call(tree node, State &s, bool standalone = false) {
        tree fn = get_callee_fndecl(node);
        auto range = EXPR_LOCATION_RANGE(node);
        auto loc = make_location(range.m_start, range);
        if (!fn || TREE_CODE(fn) != FUNCTION_DECL)
            throw Unsupported{loc, "indirect call"};
        if (DECL_DEFAULTED_FN(fn) && call_expr_nargs(node) == 2 && identifier(fn) == "operator==" &&
            receiver(DECL_ARGUMENTS(fn))) {
            auto a = eval(object(CALL_EXPR_ARG(node, 0)), s);
            auto b = eval(object(CALL_EXPR_ARG(node, 1)), s);
            return boolean(a == b);
        }
        if (DECL_DECLARED_CONSTEXPR_P(fn) && !DECL_HAS_CONTRACTS_P(fn) && !annotated(fn, "spec")) {
            tree folded = maybe_constant_value(node);
            if (folded && TREE_CODE(folded) == CONSTRUCTOR && string_view_type(TREE_TYPE(folded)))
                return literal_view(folded, s);
            if (folded && TREE_CODE(folded) == INTEGER_CST)
                return eval(folded, s);
        }
        if (in_system_header_at(DECL_SOURCE_LOCATION(fn))) {
            std::string name = signature(fn);
            auto arg = [&](int i) { return object(CALL_EXPR_ARG(node, i)); };
            if ((DECL_CONSTRUCTOR_P(fn) || (standalone && DECL_ASSIGNMENT_OPERATOR_P(fn))) &&
                call_expr_nargs(node) &&
                (expected_type(value_type(arg(0))) || unexpected_type(value_type(arg(0))))) {
                expr val = expected_init(node, s, value_type(arg(0)));
                s.values.insert_or_assign(arg(0), val);
                return val;
            }
            if (name.find("std::to_underlying") != std::string::npos)
                return eval(CALL_EXPR_ARG(node, 0), s);
            if (name.find("std::ranges::__find_fn::operator()") != std::string::npos &&
                call_expr_nargs(node) == 4)
                return find_row(node, s);
            if (name.find("std::ranges::__contains_fn::operator()") != std::string::npos &&
                call_expr_nargs(node) >= 3 && TREE_CODE(arg(1)) == COMPONENT_REF)
                return lookup(arg(1), s, CALL_EXPR_ARG(node, 2));
            if (name.find("std::array<") != std::string::npos && call_expr_nargs(node)) {
                if (name.find("::end(") != std::string::npos) {
                    elements(arg(0));
                    return ctx.bv_val(0, 64);
                }
                if (name.find("::operator[]") != std::string::npos && call_expr_nargs(node) == 2)
                    return at(arg(0), CALL_EXPR_ARG(node, 1), s);
            }
            if (call_expr_nargs(node) == 2 && name.find("operator==") != std::string::npos) {
                tree a = arg(0), b = arg(1);
                if (expected_type(value_type(a)))
                    return compare_expected(a, b, s);
                if (expected_type(value_type(b)))
                    return compare_expected(b, a, s);
                if (string_view_type(value_type(a)) && string_view_type(value_type(b)))
                    return boolean(eval(a, s) == eval(b, s));
            }
            if (call_expr_nargs(node) && string_view_type(value_type(arg(0)))) {
                if (name.find("::empty(") != std::string::npos)
                    return boolean(eval(arg(0), s).length() == 0);
                if (name.find("::size(") != std::string::npos || name.find("::length(") != std::string::npos)
                    return z3::int2bv(width(node), eval(arg(0), s).length());
                if (DECL_CLASS_SCOPE_P(fn) && string_view_type(DECL_CONTEXT(fn)))
                    throw Unsupported{loc, "unsupported std::string_view operation " + identifier(fn)};
            }
            if (call_expr_nargs(node) && expected_type(value_type(arg(0)))) {
                Expected layout(value_type(arg(0)), loc);
                expr val = eval(arg(0), s);
                if (name.find("operator bool") != std::string::npos ||
                    name.find("::has_value(") != std::string::npos)
                    return boolean(layout.valid(val));
                bool error = name.find("::error(") != std::string::npos;
                if (error || name.find("operator*") != std::string::npos ||
                    name.find("operator->") != std::string::npos ||
                    name.find("::value(") != std::string::npos) {
                    require(s, error ? !layout.valid(val) : layout.valid(val), loc,
                            error ? "expected error accessed on success" : "empty expected dereference");
                    return layout.payload(val, !error);
                }
            }
            if (decl_in_std_namespace_p(fn) && DECL_NAME(fn) &&
                !strcmp(IDENTIFIER_POINTER(DECL_NAME(fn)), "move"))
                return eval(arg(0), s);
            if (name.find("std::terminate(") != std::string::npos) {
                require(s, ctx.bool_val(false), loc, "reachable termination");
                return ctx.bv_val(0, 1);
            }
        }
        if (marker(node) == Marker::old && (s.entry || s.mode == Mode::proof || s.mode == Mode::hypothesis)) {
            bool assume = s.mode == Mode::hypothesis || s.mode == Mode::summary;
            State entry{s.path, s.entry ? *s.entry : inputs, assume ? Mode::summary : Mode::predicate};
            expr old = eval(CALL_EXPR_ARG(node, 0), entry);
            s.path = entry.path;
            return old;
        }
        if (marker(node) != Marker::none)
            throw Unsupported{loc, "misplaced proof marker"};
        auto summary = summaries.find(signature(fn));
        bool known = summary != summaries.end() && !summary->second.empty();
        bool ctor = DECL_CONSTRUCTOR_P(fn);
        bool is_spec = annotated(fn, "spec");
        bool is_lemma = annotated(fn, "lemma");
        if ((is_spec || is_lemma) && !verified_helpers.contains(DECL_UID(fn)))
            throw Unsupported{loc, "proof helper must be verified before use"};
        if (s.mode != Mode::body && receiver(DECL_ARGUMENTS(fn)) &&
            !TYPE_READONLY(TREE_TYPE(TREE_TYPE(DECL_ARGUMENTS(fn)))))
            throw Unsupported{loc, "mutating receiver in predicate"};
        if (!known && expected_type(TREE_TYPE(node)) && !DECL_HAS_CONTRACTS_P(fn))
            throw Unsupported{loc, "missing std::expected summary for " + signature(fn)};
        if (!known && !is_spec &&
            (s.mode != Mode::body || is_specification || (is_lemma_definition && !is_lemma)))
            throw Unsupported{loc, "only pure specification calls are allowed here"};
        if (fn == function && !recursion_measure && !DECL_HAS_CONTRACTS_P(fn))
            throw Unsupported{loc, "recursive call"};

        tree self = nullptr, instance = nullptr, owner = nullptr;
        tree ref = nullptr, actual = nullptr;
        Bindings args;
        int i = 0;
        for (tree p = DECL_ARGUMENTS(fn); p; p = DECL_CHAIN(p)) {
            if (i >= call_expr_nargs(node))
                throw Unsupported{loc, "missing argument"};
            tree arg = CALL_EXPR_ARG(node, i);
            if (!string_view_type(value_type(p))) {
                try {
                    width(p);
                } catch (Unsupported issue) {
                    issue.location = loc;
                    throw issue;
                }
            }
            if (receiver(p)) {
                self = p;
                instance = object(arg);
                if (TYPE_READONLY(TREE_TYPE(TREE_TYPE(p))) && !s.values.contains(instance)) {
                    args.emplace(p, eval(instance, s));
                    ++i;
                    continue;
                }
                if (TREE_CODE(instance) == CALL_EXPR && call_expr_nargs(instance) == 1) {
                    tree container = object(CALL_EXPR_ARG(instance, 0));
                    if (expected_type(TREE_TYPE(container)) && s.values.contains(container)) {
                        owner = container;
                        args.emplace(p, eval(instance, s));
                        ++i;
                        continue;
                    }
                }
                if (!ctor && !s.values.contains(instance))
                    throw Unsupported{loc, "unknown receiver"};
                args.emplace(p, ctor ? ctx.bv_val(0, width(p)) : s.values.at(instance));
                ++i;
                continue;
            }
            if (TREE_CODE(TREE_TYPE(p)) == REFERENCE_TYPE) {
                if (ref || !standalone || fn == function)
                    throw Unsupported{loc, "unsupported reference argument " + identifier(p) + " of type " +
                                               type_name_of(TREE_TYPE(p))};
                ref = p;
                actual = reference_argument(arg);
                if (!actual || !s.values.contains(actual) || width(actual) != width(p))
                    throw Unsupported{loc, "unsupported reference binding for " + identifier(p) +
                                               " of type " + type_name_of(TREE_TYPE(p))};
                arg = actual;
            }
            args.emplace(p, is_lemma ? proof_expression(arg, s) : eval(arg, s));
            ++i;
        }
        if (i != call_expr_nargs(node))
            throw Unsupported{loc, "unmapped arguments"};
        if (returning_guards.contains(DECL_UID(fn)))
            s.path = s.path && truth(args.at(DECL_ARGUMENTS(fn)));
        State callee{s.path, args};
        if (is_spec) {
            tree body = spec_body(fn);
            if (!body)
                throw Unsupported{loc, "specification body unavailable"};
            callee.mode =
                s.mode == Mode::summary || s.mode == Mode::hypothesis ? Mode::summary : Mode::predicate;
            expr result = eval(body, callee);
            s.path = callee.path;
            return result;
        }
        auto update_receiver = [&](const expr &value) {
            if (owner) {
                Expected layout(TREE_TYPE(owner), loc);
                s.values.insert_or_assign(owner, layout.pack(true, value));
            } else {
                s.values.insert_or_assign(instance, value);
            }
        };
        contracts(fn, callee, PRECONDITION_STMT, loc, nullptr, &args);
        if (known && !ref) {
            expr value = instantiate(fn, args, summary->second);
            s.path = callee.path;
            if (self && expected_type(TREE_TYPE(node)) && !TYPE_READONLY(TREE_TYPE(TREE_TYPE(self)))) {
                update_receiver(value.extract(width(self) - 1, 0));
                value = value.extract(value.get_sort().bv_size() - 1, width(self));
            }
            if (ctor && standalone)
                s.values.insert_or_assign(instance, value);
            return value;
        }
        if (ctor) {
            if (indexing && getenv("SUTURE_RETRY"))
                std::ofstream{getenv("SUTURE_RETRY")};
            throw Unsupported{loc, "constructor without summary"};
        }
        if (self && !TYPE_READONLY(TREE_TYPE(TREE_TYPE(self)))) {
            if (!standalone)
                throw Unsupported{loc, "nested mutating call"};
            auto after = fresh(self);
            callee.values.insert_or_assign(self, after);
            update_receiver(after);
        }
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
        expr test = truth(eval(IF_COND(node), s)).simplify();
        if (test.is_true() || test.is_false()) {
            statement(test.is_true() ? THEN_CLAUSE(node) : ELSE_CLAUSE(node), s);
            return;
        }
        State yes = s.assuming(test), no = s.assuming(!test);
        statement(THEN_CLAUSE(node), yes);
        statement(ELSE_CLAUSE(node), no);
        merge(s, test, yes, no);
    }

    void merge(State &s, const expr &test, State &yes, State &no) {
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

    void selection(tree node, State &s) {
        tree body = SWITCH_STMT_BODY(node);
        if (body && TREE_CODE(body) == BIND_EXPR) body = BIND_EXPR_BODY(body);
        if (!body || TREE_CODE(body) != STATEMENT_LIST)
            throw Unsupported{location(node), "switch body"};
        expr value = eval(SWITCH_STMT_COND(node), s);
        expr unmatched = ctx.bool_val(true);
        std::map<tree, expr> guards;
        for (auto it = tsi_start(body); !tsi_end_p(it); tsi_next(&it)) {
            tree label = tsi_stmt(it);
            if (TREE_CODE(label) != CASE_LABEL_EXPR || !CASE_LOW(label))
                continue;
            if (CASE_HIGH(label))
                throw Unsupported{location(label), "case range"};
            expr match = value == ctx.bv_val(static_cast<uint64_t>(TREE_INT_CST_LOW(CASE_LOW(label))),
                                             value.get_sort().bv_size());
            guards.emplace(label, match);
            unmatched = unmatched && !match;
        }
        State initial = s, active = s.assuming(ctx.bool_val(false));
        s = active;
        bool fallback = false;
        for (auto it = tsi_start(body); !tsi_end_p(it); tsi_next(&it)) {
            tree stmt = tsi_stmt(it);
            if (TREE_CODE(stmt) == CASE_LABEL_EXPR) {
                fallback |= !CASE_LOW(stmt);
                State incoming = initial.assuming(CASE_LOW(stmt) ? guards.at(stmt) : unmatched);
                State prior = active;
                merge(active, incoming.path, incoming, prior);
            } else if (TREE_CODE(stmt) == BREAK_STMT) {
                State prior = s;
                merge(s, active.path, active, prior);
                active = initial.assuming(ctx.bool_val(false));
            } else {
                statement(stmt, active);
            }
        }
        State prior = s;
        merge(s, active.path, active, prior);
        if (!fallback) {
            State rest = initial.assuming(unmatched), matched = s;
            merge(s, rest.path, rest, matched);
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
        case VOID_CST: return;
        case SWITCH_STMT: selection(node, s); return;
        case FOR_STMT: {
            tree cond = FOR_COND(node);
            if (cond && TREE_CODE(cond) == NE_EXPR && ranges.contains(target(TREE_OPERAND(cond, 0)))) {
                tree cursor = target(TREE_OPERAND(cond, 0));
                tree data = ranges.at(cursor);
                for (unsigned i = 0; i < CONSTRUCTOR_NELTS(data) && !s.path.is_false(); ++i) {
                    tree item = element(data, i);
                    if (TREE_CODE(item) == CONSTRUCTOR && TREE_CODE(TREE_TYPE(item)) == RECORD_TYPE)
                        constant_rows[cursor] = item;
                    else
                        s.values.insert_or_assign(cursor, eval(item, s));
                    statement(FOR_BODY(node), s);
                }
                return;
            }
            [[fallthrough]];
        }
        case WHILE_STMT: loop(node, s); return;
        case BREAK_STMT:
        case CONTINUE_STMT: throw Unsupported{location(node), "break or continue in loop"};
        case DO_STMT: throw Unsupported{location(node), "loop (do-while)"};
        case ASSERTION_STMT: {
            expr ok = condition(node, s, Mode::predicate);
            require(s, ok, location(node), "contract assertion violation", node);
            return;
        }
        case STATEMENT_LIST:
            for (auto it = tsi_start(node); !tsi_end_p(it) && !s.path.is_false(); tsi_next(&it))
                statement(tsi_stmt(it), s);
            return;
        case BIND_EXPR: statement(BIND_EXPR_BODY(node), s); return;
        case CLEANUP_POINT_EXPR:
        case MUST_NOT_THROW_EXPR:
        case EXPR_STMT: statement(TREE_OPERAND(node, 0), s); return;
        case IF_STMT: branch(node, s); return;
        case RETURN_EXPR: {
            tree value = return_value(node);
            if (value) {
                expr result = eval(value, s);
                tree self = DECL_ARGUMENTS(function);
                if (receiver(self) && !TYPE_READONLY(TREE_TYPE(TREE_TYPE(self))) &&
                    expected_type(TREE_TYPE(value)))
                    returns.emplace_back(s.path, z3::concat(result, s.values.at(self)));
                else
                    returns.emplace_back(s.path, result);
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
            if (DECL_ARTIFICIAL(var) && DECL_NAME(var)) {
                std::string_view name = IDENTIFIER_POINTER(DECL_NAME(var));
                if (name == "__for_begin") {
                    if (DECL_INITIAL(var))
                        ranges[var] = elements(DECL_INITIAL(var));
                    return;
                }
                if (name == "__for_range" || name == "__for_end")
                    return;
            }
            if (DECL_INITIAL(var) && TREE_CODE(TREE_TYPE(var)) == REFERENCE_TYPE
                && TYPE_READONLY(TREE_TYPE(TREE_TYPE(var))) && constant_rows.contains(object(DECL_INITIAL(var)))) {
                constant_rows[var] = constant_rows.at(object(DECL_INITIAL(var)));
                return;
            }
            if (DECL_DECLARED_CONSTEXPR_P(var) && standard(TREE_TYPE(var), "array"))
                return;
            if (!table_type(var) && !string_view_type(TREE_TYPE(var)))
                width(var);
            if (DECL_INITIAL(var)) {
                tree init = DECL_INITIAL(var);
                s.values.insert_or_assign(var, annotated(var, "ghost") ? proof_expression(init, s)
                                                                       : eval(init, s));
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
            if (TREE_CODE(var)==INDIRECT_REF && TREE_CODE(object(var))==COMPONENT_REF)
                var = object(var);
            if (TREE_CODE(var) == COMPONENT_REF) {
                tree field = TREE_OPERAND(var, 1);
                tree base = object(TREE_OPERAND(var, 0));
                if (!s.values.contains(base) ||
                    (TREE_CODE(node) != MODIFY_EXPR && TREE_CODE(node) != INIT_EXPR))
                    throw Unsupported{location(node), "member assignment"};
                expr old = s.values.at(base), value = eval(TREE_OPERAND(node, 1), s);
                s.values.insert_or_assign(base, write_field(old, field, value));
                return;
            }
            if (TREE_CODE(var) == VAR_DECL && DECL_ARTIFICIAL(var) && DECL_NAME(var)) {
                std::string_view name = IDENTIFIER_POINTER(DECL_NAME(var));
                if (name == "__for_end")
                    return;
                if (name == "__for_begin") {
                    tree init = unwrap_statement(TREE_OPERAND(node, 1));
                    if (TREE_CODE(init) != CALL_EXPR || call_expr_nargs(init) != 1)
                        throw Unsupported{location(node), "range iterator"};
                    tree range = object(CALL_EXPR_ARG(init, 0));
                    if (TREE_CODE(range) != VAR_DECL || !DECL_INITIAL(range))
                        throw Unsupported{location(node), "range object"};
                    ranges[var] = elements(DECL_INITIAL(range));
                    return;
                }
            }
            if (DECL_ARTIFICIAL(function) && TREE_CODE(node) == INIT_EXPR && TREE_CODE(var) == VAR_DECL &&
                TREE_STATIC(var)) {
                eval(TREE_OPERAND(node, 1), s);
                return;
            }
            if ((TREE_CODE(var) != VAR_DECL && TREE_CODE(var) != PARM_DECL) ||
                DECL_CONTEXT(var) != function || TREE_STATIC(var))
                throw Unsupported{location(node), "non-local assignment"};
            if (!table_type(var) && !string_view_type(TREE_TYPE(var)))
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
        default: break;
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
    ~Verifier() {
        if (indexing || !getenv("SUTURE_LOG"))
            return;
        auto file = DECL_SOURCE_FILE(function);
        std::error_code ec;
        auto path = std::filesystem::weakly_canonical(file ? file : "", ec);
        std::string id = path.string() + ":" + std::to_string(DECL_SOURCE_LINE(function)) + ":" +
                         decl_as_string(function, TFF_SCOPE | TFF_RETURN_TYPE);
        std::replace_if(id.begin(), id.end(), [](char c) { return c == '\t' || c == '\n'; }, ' ');
        std::ofstream log(getenv("SUTURE_LOG"), std::ios::app);
        log << id << '\t'
            << (violations    ? "violated"
                : complete    ? "fully_verified"
                : obligations ? "partially_verified"
                              : "unsupported")
            << '\t' << violations;
        for (auto &reason : reasons)
            log << '\t' << reason;
        log << '\n';
    }

    explicit Verifier(tree fn) : function(fn) {}

    void run() {
        solver.set("timeout", 2000u);
        try {
            auto loc = DECL_SOURCE_LOCATION(function);
            if (is_specification && (is_lemma_definition || !DECL_DECLARED_CONSTEXPR_P(function) ||
                                     !spec_body(function) || DECL_HAS_CONTRACTS_P(function)))
                throw Unsupported{loc, "spec requires a constexpr function with one return expression"};
            if (is_lemma_definition &&
                (!VOID_TYPE_P(TREE_TYPE(TREE_TYPE(function))) || !DECL_HAS_CONTRACTS_P(function)))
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
            for (auto &[p,x] : inputs)
                if (x.is_seq()) {
                    auto max = ctx.bv_val(uint64_t(-1), TYPE_PRECISION(size_type_node));
                    s.path = s.path && x.length() <= z3::bv2int(max, false);
                }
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
            if (indexing && complete && serial == inputs.size() && !DECL_HAS_CONTRACTS_P(function)) {
                tree p = DECL_ARGUMENTS(function);
                if (DECL_CONSTRUCTOR_P(function) && p && s.values.contains(p)
                    && !z3::eq(s.values.at(p), inputs.at(p)))
                    publish(function, s.values.at(p));
                else if (!returns.empty() && (!receiver(p) || TYPE_READONLY(TREE_TYPE(TREE_TYPE(p))) || standard(TREE_TYPE(TREE_TYPE(function)), "expected")) ) {
                    expr result = returns.back().second;
                    for (auto &[path, value] : returns)
                        result = z3::ite(path, value, result);
                    publish(function, result);
                }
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
    if (DECL_IMMEDIATE_FUNCTION_P(fn) || DECL_CLONED_FUNCTION_P(fn)) return;
    if (!DECL_SAVED_TREE(fn) || in_system_header_at(DECL_SOURCE_LOCATION(fn)))
        return;
    if (DECL_ARTIFICIAL(fn)) {
        std::string_view name = DECL_NAME(fn) ? IDENTIFIER_POINTER(DECL_NAME(fn)) : "";
        if (!name.starts_with("__static_initialization_and_destruction_"))
            return;
    }
    if (checks_first_argument(fn)) returning_guards.insert(DECL_UID(fn));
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
    load_index();
    register_callback(info->base_name, PLUGIN_ATTRIBUTES, register_proof_attributes, nullptr);
    register_callback(info->base_name, PLUGIN_PRE_GENERICIZE, verify, nullptr);
    return 0;
}
