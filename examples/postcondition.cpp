int twice(const int x)
    pre (x >= 0 && x <= 100)
    post (result: result == 2 * x)
{
    return x + 1;
}
