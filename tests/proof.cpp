#include "../examples/proof.cpp"

void check_balance() {
    int balance = 100;
    withdraw(balance, 20);
    SUTURE_ASSERT(balance == 80);
}

int annotated(const int n)
    pre (n >= 0 && n <= 100)
    post (r: r == 2 * n)
{
    int result = 0;
    for (int i = 0; i < n; ++i) {
        SUTURE_PROOF(
            proof::invariant(i >= 0 && i <= n);
            proof::invariant(result == 2 * i);
            proof::decreases(n - i);
        )
        result += 2;
    }
    return result;
}

int shift(int x) pre (x > 0) {
    SUTURE_PROOF([[proof::ghost]] const auto initial = x;)
    --x;
    SUTURE_ASSERT(x == initial - 1 && x == proof::old(x) - 1);
    return x;
}

int climb(const int i, const int n)
    pre (i >= 0 && i <= n)
    post (r: r == n)
{
    SUTURE_DECREASES(n - i);
    if (i == n)
        return i;
    return climb(i + 1, n);
}
