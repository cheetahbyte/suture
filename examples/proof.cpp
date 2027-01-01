#include <suture/proof.hpp>

SUTURE_SPEC constexpr bool valid_depth(int depth, int max_depth) {
    return depth >= 0 && depth <= max_depth;
}

int descend(const int depth, const int limit)
    pre (valid_depth(depth, limit))
    pre (depth < limit)
    post (result: valid_depth(result, limit))
{
    return depth + 1;
}

int count_to(const int n)
    pre (n >= 0)
    post (result: result == n)
{
    int i = 0;
    while (i < n) {
        SUTURE_INVARIANT(i >= 0);
        SUTURE_INVARIANT(i <= n);
        SUTURE_DECREASES(n - i);
        ++i;
    }
    return i;
}

SUTURE_PROOF(
    [[proof::lemma]] void difference_is_bounded(const int a, const int b)
        pre (a >= b && b >= 0)
        post (a - b >= 0 && a - b <= a)
    {}
)

void withdraw(int& balance, const int amount)
    pre (amount >= 0)
    pre (balance >= amount)
    SUTURE_PROOF(post (balance == proof::old(balance) - amount))
{
    SUTURE_GHOST(original_balance, balance);
    SUTURE_PROOF(difference_is_bounded(original_balance, amount);)
    balance -= amount;
    SUTURE_ASSERT(balance == original_balance - amount);
    SUTURE_ASSERT(balance >= 0);
}
