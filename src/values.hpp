#pragma once

namespace {

tree type_argument(tree type, unsigned i) {
    return TREE_VEC_ELT(INNERMOST_TEMPLATE_ARGS(CLASSTYPE_TI_ARGS(TYPE_MAIN_VARIANT(type))), i);
}

bool string_view_type(tree type) {
    return type && standard(TYPE_MAIN_VARIANT(type), "basic_string_view") &&
           TYPE_MAIN_VARIANT(type_argument(type, 0)) == char_type_node;
}

bool expected_type(tree type) { return type && standard(TYPE_MAIN_VARIANT(type), "expected"); }

bool unexpected_type(tree type) { return type && standard(TYPE_MAIN_VARIANT(type), "unexpected"); }

std::string type_name_of(tree type) { return type ? type_as_string(type, TFF_SCOPE) : "<unknown>"; }

std::string identifier(tree decl) {
    return DECL_P(decl) && DECL_NAME(decl) ? IDENTIFIER_POINTER(DECL_NAME(decl)) : "";
}

unsigned type_width(tree type, location_t loc, std::string path) {
    auto unsupported = [&](std::string reason) {
        return Unsupported{loc, reason + " (" + (path.empty() ? "" : path + ": ") + type_name_of(type) + ")"};
    };
    if (type && TREE_CODE(type) == RECORD_TYPE && !TYPE_VOLATILE(type)) {
        if (standard(TYPE_MAIN_VARIANT(type), "array")) {
            tree size = type_argument(type, 1);
            if (!tree_fits_uhwi_p(size) || !tree_to_uhwi(size) || tree_to_uhwi(size) > 256)
                throw unsupported("unsupported array extent");
            return tree_to_uhwi(size) * type_width(type_argument(type, 0), loc, path + "[]");
        }
        if (expected_type(type)) {
            auto value = type_argument(type, 0);
            unsigned v = VOID_TYPE_P(value) ? 0 : type_width(value, loc, path + ".value");
            unsigned e = type_width(type_argument(type, 1), loc, path + ".error");
            return 1 + std::max(v, e);
        }
        if (unexpected_type(type))
            return type_width(type_argument(type, 0), loc, path + ".error");
        unsigned bits = 0;
        for (tree field = TYPE_FIELDS(type); field; field = DECL_CHAIN(field)) {
            if (TREE_CODE(field) != FIELD_DECL)
                continue;
            auto member = type_name_of(type) + "::" + identifier(field);
            if (DECL_ARTIFICIAL(field))
                throw unsupported("unsupported object layout at " + member);
            if (DECL_BIT_FIELD(field))
                throw unsupported("unsupported field " + member + " of type " +
                                  type_name_of(TREE_TYPE(field)));
            bits += type_width(TREE_TYPE(field), loc, path.empty() ? member : path + " -> " + member);
        }
        if (bits)
            return bits;
        throw unsupported("object has no modeled fields");
    }
    if (type && TREE_CODE(type) == POINTER_TYPE)
        throw unsupported("unsupported pointer");
    if (type && TREE_CODE(type) == UNION_TYPE)
        throw unsupported("unsupported union");
    if (type && TREE_CODE(type) == REAL_TYPE)
        throw unsupported("unsupported floating-point value");
    if (!type ||
        (TREE_CODE(type) != ENUMERAL_TYPE && TREE_CODE(type) != INTEGER_TYPE &&
         TREE_CODE(type) != BOOLEAN_TYPE) ||
        TYPE_PRECISION(type) > 64 || TYPE_VOLATILE(type))
        throw unsupported("expected a non-volatile integer of at most 64 bits");
    return TYPE_PRECISION(type);
}

unsigned width(tree node) {
    auto type = receiver(node) ? TREE_TYPE(TREE_TYPE(node)) : value_type(node);
    return type_width(type, location(node), identifier(node));
}

z3::sort byte_sequence(z3::context &ctx) {
    auto byte = ctx.bv_sort(8);
    return ctx.seq_sort(byte);
}

z3::expr resize_bits(z3::expr value, unsigned bits, bool sign = false) {
    unsigned from = value.get_sort().bv_size();
    if (from == bits)
        return value;
    if (from > bits)
        return value.extract(bits - 1, 0);
    return sign ? z3::sext(value, bits - from) : z3::zext(value, bits - from);
}

struct Expected {
    unsigned values, errors;

    explicit Expected(tree type, location_t loc) {
        tree value = type_argument(type, 0);
        values = VOID_TYPE_P(value) ? 0 : type_width(value, loc, "value");
        errors = type_width(type_argument(type, 1), loc, "error");
    }

    unsigned slot() const { return std::max(values, errors); }

    z3::expr pack(bool ok, const z3::expr &data) const {
        auto &ctx = data.ctx();
        auto bits = ok ? values : errors;
        auto raw = bits ? resize_bits(data, bits) : ctx.bv_val(0, 1);
        return z3::concat(ctx.bv_val(ok ? 1 : 0, 1), resize_bits(raw, slot()));
    }

    z3::expr valid(const z3::expr &x) const { return x.extract(slot(), slot()) == 1; }
    z3::expr payload(const z3::expr &x, bool ok) const {
        auto bits = ok ? values : errors;
        return bits ? x.extract(bits - 1, 0) : x.ctx().bv_val(0, 1);
    }
};

}
