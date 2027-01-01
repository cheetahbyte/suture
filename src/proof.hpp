#pragma once

#include "stringpool.h"
#include "attribs.h"

namespace {

struct Unsupported {
    location_t location;
    const char *reason;
};

location_t location(tree node) {
    return DECL_P(node) ? DECL_SOURCE_LOCATION(node) : EXPR_LOCATION(node);
}

void register_proof_attributes(void *, void *) {
    static const attribute_spec attributes[] = {
        {"spec", 0, 0, true, false, false, false, nullptr, nullptr},
        {"ghost", 0, 0, true, false, false, false, nullptr, nullptr},
        {"lemma", 0, 0, true, false, false, false, nullptr, nullptr},
    };
    static const scoped_attribute_specs ns{"proof", attributes};
    register_scoped_attributes(ns);
}

bool annotated(tree decl, const char *name) {
    return lookup_attribute("proof", name, DECL_ATTRIBUTES(decl));
}

enum class Marker { none, invariant, decreases, assertion, old };

Marker marker(tree node) {
    if (!node || TREE_CODE(node) != CALL_EXPR || call_expr_nargs(node) != 1)
        return Marker::none;
    tree fn = get_callee_fndecl(node);
    if (!fn || !DECL_NAME(fn))
        return Marker::none;
    tree ns = DECL_CONTEXT(fn);
    if (!ns || TREE_CODE(ns) != NAMESPACE_DECL || CP_DECL_CONTEXT(ns) != global_namespace
        || !DECL_NAME(ns) || std::string_view(IDENTIFIER_POINTER(DECL_NAME(ns))) != "proof")
        return Marker::none;
    std::string_view name = IDENTIFIER_POINTER(DECL_NAME(fn));
    if (name == "invariant") return Marker::invariant;
    if (name == "decreases") return Marker::decreases;
    if (name == "assert_that") return Marker::assertion;
    if (name == "old") return Marker::old;
    return Marker::none;
}

tree unwrap_statement(tree node) {
    while (node && (TREE_CODE(node) == CLEANUP_POINT_EXPR || TREE_CODE(node) == EXPR_STMT
                    || TREE_CODE(node) == MUST_NOT_THROW_EXPR
                    || (TREE_CODE(node) == CONVERT_EXPR && VOID_TYPE_P(TREE_TYPE(node)))))
        node = TREE_OPERAND(node, 0);
    return node;
}

tree first_statement(tree node) {
    node = unwrap_statement(node);
    if (node && TREE_CODE(node) == BIND_EXPR)
        node = BIND_EXPR_BODY(node);
    if (node && TREE_CODE(node) == STATEMENT_LIST) {
        auto it = tsi_start(node);
        node = tsi_end_p(it) ? nullptr : tsi_stmt(it);
    }
    return unwrap_statement(node);
}

tree target(tree node) {
    while (TREE_CODE(node) == VIEW_CONVERT_EXPR || TREE_CODE(node) == NOP_EXPR
           || TREE_CODE(node) == NON_LVALUE_EXPR)
        node = TREE_OPERAND(node, 0);
    if (TREE_CODE(node) == INDIRECT_REF && TREE_CODE(TREE_OPERAND(node, 0)) == PARM_DECL
        && TREE_CODE(TREE_TYPE(TREE_OPERAND(node, 0))) == REFERENCE_TYPE)
        return TREE_OPERAND(node, 0);
    return node;
}

tree reference_argument(tree arg) {
    arg = target(arg);
    if (TREE_CODE(arg) == ADDR_EXPR)
        return target(TREE_OPERAND(arg, 0));
    if (TREE_CODE(arg) == PARM_DECL && TREE_CODE(TREE_TYPE(arg)) == REFERENCE_TYPE)
        return arg;
    return nullptr;
}

tree value_type(tree node) {
    tree type = TREE_TYPE(node);
    if (TREE_CODE(node) == PARM_DECL && TREE_CODE(type) == REFERENCE_TYPE)
        return TREE_TYPE(type);
    return type;
}

tree return_value(tree node) {
    tree value = TREE_OPERAND(node, 0);
    if (value && TREE_CODE(value) == INIT_EXPR)
        value = TREE_OPERAND(value, 1);
    return value;
}

tree spec_body(tree fn) {
    tree body = unwrap_statement(DECL_SAVED_TREE(fn));
    if (body && TREE_CODE(body) == RETURN_EXPR)
        return return_value(body);
    return nullptr;
}

}
