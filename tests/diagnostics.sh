#!/bin/sh
set -eu
export LC_ALL=C
driver=$1

check() {
    status=0
    output=$("$driver" -fdiagnostics-color=never "$@" 2>&1) || status=$?
    printf '%s\n' "$output"
    if [ "$status" -ne "$expected_status" ] ||
       [ "$(printf '%s\n' "$output" | grep -Ec '(error|warning): ')" -ne "$count" ]; then
        exit 1
    fi
}

expect() {
    printf '%s\n' "$output" | grep -Fq "$1" || { echo "Missing diagnostic: $1"; exit 1; }
}

expected_status=1
count=2
check examples/violation.cpp
expect 'violation.cpp:7:12: error: precondition violation'
expect 'violation.cpp:11:19: error: precondition violation'
expect 'error: precondition violation'
expect 'required: x >= 0'
expect 'actual: x = -1'

count=1
check examples/postcondition.cpp
expect 'error: postcondition violation'
expect 'required: result == 2 * x'
expect 'actual: x = 0'
expect 'actual: result = 1'

count=7
check -x c++ - <<'CPP'
int add(int x) { return x + 1; }
int sub(int x) { return x - 1; }
int neg(int x) { return -x; }
int mul(int x) { return 2 * x; }
int div_min(int x) { return x / -1; }
int mod_min(int x) { return x % -1; }
int div_zero(int x) { return 1 / x; }
CPP
expect 'error: signed overflow'
expect 'actual: x = 2147483647'
expect 'actual: x = -2147483648'
expect 'error: division by zero'
expect 'actual: x = 0'

count=1
check -x c++ - <<'CPP'
int f(int a, int b) pre (a < b);
auto result = f(3, 2);
CPP
expect 'error: precondition violation'
expect 'actual: a = 3'
expect 'actual: b = 2'

check -x c++ - <<'CPP'
void check(int x) { contract_assert(x > 0); }
CPP
expect 'error: contract assertion violation'

expected_status=0
count=4
check -x c++ - <<'CPP'
int loop(int x) { do { --x; } while (x > 0); return x; }
int recur(int x) { return recur(x); }
int pointer(int *x) { return *x; }
int shifted(int x) { return x << 1; }
CPP
expect 'warning: unverified: loop'
expect 'warning: unverified: recursive call'
expect 'warning: unverified: expected a non-volatile integer'
expect 'warning: unverified: lshift_expr'

expected_status=1
count=1
check -Werror -x c++ - <<'CPP'
int loop(int x) { do { --x; } while (x > 0); return x; }
CPP
expect 'error: unverified: loop'

count=5
check -x c++ - <<'CPP'
#include <suture/proof.hpp>
void entry(int n) {
    int i = 0;
    while (i < n) {
        SUTURE_INVARIANT(i > 0);
        ++i;
    }
}
void step(int n) {
    int i = 0;
    while (i < n) {
        SUTURE_INVARIANT(i == 0);
        ++i;
    }
}
void progress(int n) {
    int i = 0;
    while (i < n) {
        SUTURE_DECREASES(i);
        ++i;
    }
}
void negative(int n) {
    while (n > 0) {
        SUTURE_DECREASES(-n);
        --n;
    }
}
int recurse(const int n) pre (n >= 0) post (r: r == 1) {
    if (n == 0) return 1;
    return recurse(n - 1) + 1;
}
CPP
expect 'error: loop invariant fails on entry'
expect 'error: loop invariant not preserved'
expect 'error: loop measure does not decrease'
expect 'error: negative loop measure'
expect 'error: postcondition violation'

count=6
check -x c++ - <<'CPP'
#include <suture/proof.hpp>
SUTURE_SPEC constexpr bool positive(int x) { return x > 0; }
int checked(int x) pre (positive(x)) { return x; }
int invalid() { return checked(0); }
int leaked(int x) { SUTURE_GHOST(snapshot, x); return snapshot; }
void stale(int x) pre (x > 0) { --x; SUTURE_ASSERT(x == proof::old(x)); }
SUTURE_SPEC constexpr int impure(int x) { return ++x; }
SUTURE_PROOF([[proof::lemma]] void false_lemma(const int x) post (x > 0) {})
void ghost(int x) pre (x > 0) { SUTURE_GHOST(before, x); --x; SUTURE_ASSERT(x == before); }
CPP
expect 'error: precondition violation'
expect 'error: ghost value escapes into runtime code'
expect 'error: proof assertion violation'
expect 'error: invalid proof helper'
expect 'error: postcondition violation'

count=1
check -Werror -x c++ - <<'CPP'
int f(const int n) pre (n >= 0) post (r: r == 1) { return f(n); }
CPP
expect 'error: unverified: recursive call does not provably decrease'

check -x c++ - <<'CPP'
#include <suture/proof.hpp>
int stuck(const int n) pre (n >= 0) post (r: r == 1) {
    SUTURE_DECREASES(n);
    return stuck(n);
}
CPP
expect 'error: recursion measure does not decrease'

check -x c++ - <<'CPP'
#include <suture/proof.hpp>
int wrong(const int n) pre (n >= 0 && n <= 100) post (r: r == 2 * n) {
    int result = 0;
    for (int i = 0; i < n; ++i) {
        SUTURE_INVARIANT(result == 2 * i);
        result += 1;
    }
    return result;
}
CPP
expect 'error: loop invariant not preserved'
