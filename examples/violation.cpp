int twice(int x)
    pre (x >= 0);

int example(int x) {
    if (x >= 0)
        return twice(x);
    return twice(x);
}

int main() {
    auto result = twice(-1);
    return result;
}
