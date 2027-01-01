#!/bin/sh
set -eu
compiler=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for level in -O0 -O2; do
    compile() {
        "$compiler" -std=c++26 -Iinclude -fcontracts -fcontract-evaluation-semantic=ignore \
            -Werror "$level" -c tests/no-overhead.cpp "$@"
    }
    compile -o "$tmp/plain.o"
    compile -DANNOTATED -o "$tmp/annotated.o"
    cmp "$tmp/plain.o" "$tmp/annotated.o"
    "$compiler" -std=c++26 -Iinclude -fcontracts -fcontract-evaluation-semantic=ignore \
        -Werror "$level" -c tests/proof.cpp -o "$tmp/proof.o"
done
