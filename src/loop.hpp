#pragma once

namespace {

struct Loop {
    tree guard;
    tree update;
    tree measure = nullptr;
    std::vector<tree> invariants;
    std::vector<tree> statements;
    std::set<tree> modified;

    static std::optional<uint64_t> stride(tree stmt, tree var) {
        tree node = unwrap_statement(stmt);
        if (!node)
            return {};
        auto code = TREE_CODE(node);
        if (code != MODIFY_EXPR && code != PREINCREMENT_EXPR && code != POSTINCREMENT_EXPR
            && code != PREDECREMENT_EXPR && code != POSTDECREMENT_EXPR)
            return {};
        if (target(TREE_OPERAND(node, 0)) != var)
            return {};
        if (code != MODIFY_EXPR)
            return code == PREINCREMENT_EXPR || code == POSTINCREMENT_EXPR ? 1 : uint64_t(-1);
        tree rhs = TREE_OPERAND(node, 1);
        if ((TREE_CODE(rhs) != PLUS_EXPR && TREE_CODE(rhs) != MINUS_EXPR)
            || target(TREE_OPERAND(rhs, 0)) != var || TREE_CODE(TREE_OPERAND(rhs, 1)) != INTEGER_CST)
            return {};
        uint64_t step = TREE_INT_CST_LOW(TREE_OPERAND(rhs, 1));
        return TREE_CODE(rhs) == PLUS_EXPR ? step : -step;
    }

    std::optional<uint64_t> stride(tree var) const {
        if (auto delta = stride(update, var))
            return delta;
        for (tree stmt : statements)
            if (auto delta = stride(stmt, var))
                return delta;
        return {};
    }

    static tree collect_writes(tree *node, int *walk, void *data) {
        if (DECL_P(*node) || TYPE_P(*node))
            *walk = 0;
        switch (TREE_CODE(*node)) {
        case CALL_EXPR:
            if (tree fn = get_callee_fndecl(*node); fn && call_expr_nargs(*node)) {
                tree p = DECL_ARGUMENTS(fn);
                if (receiver(p) && !TYPE_READONLY(TREE_TYPE(TREE_TYPE(p))))
                    static_cast<Loop *>(data)->modified.insert(object(CALL_EXPR_ARG(*node, 0)));
            }
            for (int i = 0; i < call_expr_nargs(*node); ++i) {
                tree arg = CALL_EXPR_ARG(*node, i);
                if (TREE_CODE(TREE_TYPE(arg)) == REFERENCE_TYPE)
                    static_cast<Loop *>(data)->modified.insert(reference_argument(arg));
            }
            break;
        case MODIFY_EXPR:
        case INIT_EXPR:
        case PREINCREMENT_EXPR:
        case POSTINCREMENT_EXPR:
        case PREDECREMENT_EXPR:
        case POSTDECREMENT_EXPR: {
            tree var = target(TREE_OPERAND(*node, 0));
            if (TREE_CODE(var) == COMPONENT_REF)
                var = object(TREE_OPERAND(var, 0));
            static_cast<Loop *>(data)->modified.insert(var);
            break;
        }
        default:
            break;
        }
        return nullptr;
    }

    void append(tree stmt) {
        tree call = unwrap_statement(stmt);
        auto kind = marker(call);
        if (kind != Marker::invariant && kind != Marker::decreases) {
            statements.push_back(stmt);
            return;
        }
        if (!statements.empty())
            throw Unsupported{expansion_point_location(location(call)), "loop annotations must precede the body"};
        if (kind == Marker::invariant)
            invariants.push_back(call);
        else if (measure)
            throw Unsupported{expansion_point_location(location(call)), "multiple loop measures"};
        else
            measure = call;
    }

    explicit Loop(tree node) {
        bool is_for = TREE_CODE(node) == FOR_STMT;
        guard = is_for ? FOR_COND(node) : WHILE_COND(node);
        update = is_for ? FOR_EXPR(node) : nullptr;
        tree body = is_for ? FOR_BODY(node) : WHILE_BODY(node);
        if (!guard || !body || (is_for ? FOR_COND_PREP(node) || FOR_COND_CLEANUP(node)
                                      : WHILE_COND_PREP(node) || WHILE_COND_CLEANUP(node)))
            throw Unsupported{location(node), "loop with unsupported condition"};
        cp_walk_tree_without_duplicates(&body, collect_writes, this);
        if (update)
            cp_walk_tree_without_duplicates(&update, collect_writes, this);
        if (TREE_CODE(body) == BIND_EXPR)
            body = BIND_EXPR_BODY(body);
        if (TREE_CODE(body) == STATEMENT_LIST) {
            for (auto it = tsi_start(body); !tsi_end_p(it); tsi_next(&it))
                append(tsi_stmt(it));
        } else {
            append(body);
        }
    }
};

}
