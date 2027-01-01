#ifdef ANNOTATED
#include <suture/proof.hpp>

extern int probe();
SUTURE_SPEC constexpr bool valid(int i) { return i >= 0; }
SUTURE_PROOF([[proof::lemma]] void helper(const int n) post (n == n) {})
#endif

int count(int n) {
#ifdef ANNOTATED
    SUTURE_GHOST(original, probe());
    SUTURE_ASSERT(original == proof::old(n));
    SUTURE_PROOF(helper(probe());)
#endif
    int i = 0;
    while (i < n) {
#ifdef ANNOTATED
        SUTURE_INVARIANT(valid(i) && probe());
        SUTURE_DECREASES(probe());
#endif
        ++i;
    }
    return i;
}
