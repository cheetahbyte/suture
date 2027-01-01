#pragma once

namespace {

bool indexing = getenv("SUTURE_PHASE") && !strcmp(getenv("SUTURE_PHASE"), "index");
std::map<std::string, std::string> summaries;

void diagnostic(location_t loc, const char *msg, bool violation) {
    if (indexing)
        return;
    auto policy = getenv(violation ? "SUTURE_VIOLATIONS" : "SUTURE_UNVERIFIED");
    if (policy ? !strcmp(policy, "error") : violation) {
        error_at(loc, "%s", msg);
        return;
    }
    bool previous = global_dc->warning_as_error_requested_p();
    if (policy)
        global_dc->set_warning_as_error_requested(false);
    warning_at(loc, 0, "%s", msg);
    global_dc->set_warning_as_error_requested(previous);
}

std::string signature(tree fn) {
    std::string name = decl_as_string(fn, TFF_SCOPE | TFF_RETURN_TYPE);
    if (!TREE_PUBLIC(fn) && DECL_SOURCE_FILE(fn))
        name += DECL_SOURCE_FILE(fn);
    return name;
}

void load_index() {
    if (!getenv("SUTURE_INDEX"))
        return;
    std::ifstream input(getenv("SUTURE_INDEX"));
    std::string key, value;
    while (input >> std::quoted(key) >> std::quoted(value)) {
        auto [it, added] = summaries.emplace(key, value);
        if (!added && it->second != value)
            it->second.clear();
    }
}

void publish(tree fn, const z3::expr &value) {
    auto key = signature(fn);
    z3::solver solver(value.ctx());
    solver.add(value.ctx().bv_const("result", value.get_sort().bv_size()) == value.simplify());
    auto text = solver.to_smt2();
    summaries[key] = text;
    std::ofstream(getenv("SUTURE_INDEX"), std::ios::app)
        << std::quoted(key) << ' ' << std::quoted(text) << '\n';
}

bool receiver(tree p) {
    return p && TREE_CODE(p) == PARM_DECL && DECL_ARTIFICIAL(p) && TREE_CODE(TREE_TYPE(p)) == POINTER_TYPE &&
           DECL_NAME(p) && !strcmp(IDENTIFIER_POINTER(DECL_NAME(p)), "this");
}

tree object(tree node) {
    node = target(node);
    while (TREE_CODE(node) == ADDR_EXPR || TREE_CODE(node) == INDIRECT_REF || TREE_CODE(node) == CONVERT_EXPR)
        node = target(TREE_OPERAND(node, 0));
    return node;
}

tree single_field(tree type) {
    tree field = nullptr;
    for (tree f = TYPE_FIELDS(type); f; f = DECL_CHAIN(f)) {
        if (TREE_CODE(f) != FIELD_DECL)
            continue;
        if (field || DECL_BIT_FIELD(f))
            return nullptr;
        field = f;
    }
    return field;
}

tree modeled_type(tree node) {
    tree type = receiver(node) ? TREE_TYPE(TREE_TYPE(node)) : value_type(node);
    if (type && TREE_CODE(type) == RECORD_TYPE && !TYPE_VOLATILE(type))
        if (tree field = single_field(type))
            return TREE_TYPE(field);
    return type;
}

bool standard(tree type, std::string_view name) {
    if (!type || TREE_CODE(type) != RECORD_TYPE || !TYPE_NAME(type) ||
        TREE_CODE(TYPE_NAME(type)) != TYPE_DECL)
        return false;
    auto id = DECL_NAME(TYPE_NAME(type));
    return id && name == IDENTIFIER_POINTER(id) && decl_in_std_namespace_p(TYPE_NAME(type));
}

tree element(tree init, unsigned i) {
    if (!init || TREE_CODE(init) != CONSTRUCTOR || i >= CONSTRUCTOR_NELTS(init))
        throw Unsupported{UNKNOWN_LOCATION, "constant aggregate layout"};
    return CONSTRUCTOR_ELT(init, i)->value;
}

tree elements(tree array) {
    array = object(array);
    if (TREE_CODE(array) == COMPONENT_REF)
        array = object(TREE_OPERAND(array, 0));
    if (TREE_CODE(array) != VAR_DECL || !DECL_DECLARED_CONSTEXPR_P(array))
        throw Unsupported{location(array), "non-constant array"};
    tree data = DECL_INITIAL(array);
    if (standard(TREE_TYPE(array), "array"))
        data = element(data, 0);
    if (!data || TREE_CODE(data) != CONSTRUCTOR || TREE_CODE(TREE_TYPE(data)) != ARRAY_TYPE)
        throw Unsupported{location(array), "constant array layout"};
    return data;
}

tree column(tree row, tree field) {
    if (TREE_CODE(row) != CONSTRUCTOR)
        throw Unsupported{location(field), "constant row layout"};
    unsigned i;
    tree key, value;
    FOR_EACH_CONSTRUCTOR_ELT(CONSTRUCTOR_ELTS(row), i, key, value)
    if (key == field)
        return value;
    throw Unsupported{location(field), "missing constant field"};
}

std::map<tree, tree> tables;

tree table_type(tree node) {
    tree t = TREE_TYPE(node);
    if (!t || (TREE_CODE(t) != POINTER_TYPE && TREE_CODE(t) != REFERENCE_TYPE))
        return nullptr;
    tree row = TREE_TYPE(t);
    return TREE_CODE(row) == RECORD_TYPE ? TYPE_MAIN_VARIANT(row) : nullptr;
}
}
