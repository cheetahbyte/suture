#include <climits>

int twice(const int x)
    pre (x >= 0)
    pre (x <= INT_MAX / 2)
    post (result: result == 2 * x)
{
    return x + x;
}

int example(const int x)
    post (result: result >= 0)
{
    if (x < 0 || x > INT_MAX / 2)
        return 0;
    return twice(x);
}
