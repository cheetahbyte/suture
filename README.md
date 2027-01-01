# Suture

Static verification of C++26 contracts with GCC 16 and Z3.

> [!WARNING]
> **Experimental.** Suture can miss bugs and report false positives. Unsupported
> code produces `unverified` warnings. Use `-Werror` to fail on warnings in CI.

## Build

Requires CMake 3.20+, GCC 16 with plugin headers, GMP headers and Z3 with C++
headers. The verification driver requires Python 3.9+.

```sh
cmake -S . -B build -DCMAKE_CXX_COMPILER=g++-16
cmake --build build --target check
```

## Verify a project

From your application's root, export its compilation database and run Suture.
This example assumes a sibling checkout named `suture`.

```sh
cmake -S . -B build -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
../suture/build/suture -p build --unverified=warn --violations=error --json=coverage.json
```

With no arguments, Suture looks for `compile_commands.json` in the current
directory and then in `build/`. You can also pass the JSON file directly.
Generate any required headers before running the check.

Suture checks each C++ entry in its recorded working directory, including
different configurations of the same file. It imports include paths, macros
and supported GCC flags, and uses its own GCC 16 in C++26 syntax-only mode.
Suture collects function summaries before checking all units. It retries
indexing when constructors are defined later. Flags such as `-freflection` come from the database.

Project mode keeps unsupported constructs visible as warnings even with
`-Werror` in the database. Both policy switches accept `warn` or `error` and
leave unrelated GCC diagnostics alone. Use `--json` for JSON on stdout.
Coverage groups repeated definitions by location and signature, keeping the
worst outcome. Partial means at least one obligation was checked before an
unsupported construct prevented a complete proof.

Suture models scoped enums across their underlying range, scalar fields,
simple accessors and selected GCC 16 library patterns for constant arrays
and range lookups. GCC evaluates compile-time data.
Suture tracks the active value or error of `std::expected`, including `void`
success, comparisons and checked access. It models `std::string_view` as bytes
for equality, length and emptiness. Arbitrary union aliasing, pointer lifetimes
and user-defined payload comparisons remain outside the model.
JSON reports include unsupported types and field paths per function.

To run the optional [Callosum regression](tests/callosum.py), configure Suture
with `-DSUTURE_CALLOSUM_SOURCE=/path/to/project-callosum/src` before running
`check`. The test uses temporary copies of the original lifecycle files.

## Verify a file

```sh
./build/suture examples/checked.cpp
./build/suture examples/violation.cpp  # Expected to fail
```

Suture checks preconditions, postconditions, assertions and integer arithmetic.
It can infer simple loop invariants and check direct recursion. See
[optional proof hints](examples/proof.cpp) for more complex cases.
Add Suture's `include/` to your application's include paths if you use them.
Leave `SUTURE_VERIFY` undefined in normal builds so proof statements disappear.
Your application needs no Suture or Z3 runtime library.
