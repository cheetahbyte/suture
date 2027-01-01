# Suture

Static verification of C++26 contracts with GCC 16 and Z3.

> [!WARNING]
> **Experimental.** Suture can miss bugs and report false positives. Unsupported
> code produces `unverified` warnings. Use `-Werror` to fail on warnings in CI.

## Build

Requires CMake 3.20+, GCC 16 with plugin headers, GMP headers and Z3 with C++
headers. Project verification and the test suite also use Python 3.9+.

```sh
cmake -S . -B build -DCMAKE_CXX_COMPILER=g++-16
cmake --build build --target check
```

## Verify a project

From your application's root, export its compilation database and run Suture.
This example assumes a sibling checkout named `suture`.

```sh
cmake -S . -B build -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
../suture/build/suture -p build -Werror
```

With no arguments, Suture looks for `compile_commands.json` in the current
directory and then in `build/`. You can also pass the JSON file directly.
Generate any required headers before running the check.

Suture checks each C++ entry in its recorded working directory, including
different configurations of the same file. It imports include paths, macros
and supported GCC flags, and uses its own GCC 16 in C++26 syntax-only mode.
It skips other languages and leaves build outputs untouched.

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
