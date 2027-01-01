#include <climits>

int positive(int x) pre (x > 0);

int guarded(int x) {
    if (x <= 0)
        return 0;
    return positive(x);
}

int assigned(int x) {
    int y;
    if (x > 0)
        y = x;
    else
        y = 1;
    return positive(y);
}

int clamp(int x) {
    if (x < 1)
        x = 1;
    return positive(x);
}

int absolute(const int x)
    pre (x != INT_MIN)
    post (r: r >= 0)
{
    return x < 0 ? -x : x;
}

int short_circuit(int x) {
    if (x > 0 && positive(x))
        return 1;
    return x == 0 || 42 / x > 0;
}

int bounded(const int x) noexcept
    pre (x >= 0 && x < 100)
    post (y: y == x + 1)
{
    int y = x;
    ++y;
    contract_assert(y <= 100);
    return y;
}

unsigned wrap(const unsigned x)
    post (r: r == x + 1u)
{
    return x + 1;
}

bool nonzero(const int x) post (r: r == (x != 0)) {
    return x;
}

long long widen(const int x) post (r: r == 2LL * x) {
    return static_cast<long long>(x) + x;
}

int remainder(const int x) pre (x < 0) post (r: r <= 0) {
    return x % 3;
}

int from_declaration(int x) pre (x > 0);
int from_declaration(int y) {
    return positive(y);
}

int count_to(const int n) pre (n >= 0) post (r: r == n) {
    int i = 0;
    while (i < n)
        ++i;
    return i;
}

int countdown(int n) pre (n >= 0) post (r: r == 0) {
    while (n > 0)
        --n;
    return n;
}

int twice(const int n)
    pre (n >= 0 && n <= INT_MAX / 2)
    post (r: r == 2 * n)
{
    int result = 0;
    for (int i = 0; i < n; ++i)
        result += 2;
    return result;
}

int recursive_twice(const int n)
    pre (n >= 0 && n <= INT_MAX / 2)
    post (r: r == 2 * n)
{
    if (n == 0)
        return 0;
    return recursive_twice(n - 1) + 2;
}
