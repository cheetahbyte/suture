import json
from pathlib import Path
import subprocess
import sys
import tempfile


driver, cmake, compiler = sys.argv[1:]


def verify(*args, expected=0):
    result = subprocess.run([driver, *args], cwd=root, text=True, capture_output=True)
    output = result.stdout + result.stderr
    if result.returncode != expected:
        raise AssertionError(f"{args} returned {result.returncode}\n{output}")
    return output


with tempfile.TemporaryDirectory(prefix="suture project ") as tmp:
    root = Path(tmp)
    build = root / "build"
    db = build / "compile_commands.json"
    assert "CMAKE_EXPORT_COMPILE_COMMANDS" in verify(expected=1)

    (root / "CMakeLists.txt").write_text("""
cmake_minimum_required(VERSION 3.20)
project(example LANGUAGES CXX)
add_library(example STATIC "first file.cpp" second.cpp)
target_include_directories(example PRIVATE "my headers")
target_compile_definitions(example PRIVATE "LABEL=\\"two words\\"")
set_source_files_properties("first file.cpp" PROPERTIES COMPILE_DEFINITIONS VALUE=4)
set_source_files_properties(second.cpp PROPERTIES COMPILE_DEFINITIONS VALUE=7)
target_compile_options(example PRIVATE -std=c++26 -fcontracts -fcontract-evaluation-semantic=ignore)
""")
    headers = root / "my headers"
    headers.mkdir()
    (headers / "api.hpp").write_text("""
static_assert(sizeof(LABEL) == 10);
int positive(int x) pre (x > 0);
""")
    first = root / "first file.cpp"
    first.write_text('#include "api.hpp"\nstatic_assert(VALUE == 4);\nint a() { return positive(VALUE); }\n')
    second = root / "second.cpp"
    second.write_text('#include "api.hpp"\nstatic_assert(VALUE == 7);\nint b() { return positive(VALUE); }\n')
    subprocess.run([cmake, "-S", root, "-B", build, "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], check=True)
    subprocess.run([cmake, "--build", build], check=True)
    assert "2 C++ entries checked" in verify()
    assert "2 C++ entries checked" in verify("-Werror", "-p", "build")
    first.write_text('#include "api.hpp"\nint a() { return positive(-1); }\n')
    second.write_text('#include "api.hpp"\nint b() { return positive(-2); }\n')
    output = verify("-p", "build", "-Werror", expected=1)
    assert output.count("error: precondition violation") == 2, output
    assert "2 failed" in output

    (build / "unit.cc").write_text("""
#include <suture/proof.hpp>
#include "api.hpp"
#if SUTURE_VERIFY != 1 || !defined(FORCED)
#error missing flags
#endif
int f() { return positive(VALUE); }
""")
    (build / "forced.hpp").write_text("#define FORCED 1\n")
    (build / "flags.rsp").write_text('-I "../my headers" -include forced.hpp -std=c++17')
    (build / "unit.d").write_text("unchanged")
    args = ["missing-compiler", "@flags.rsp", '-DLABEL="two words"', "-D", "VALUE=1",
            "-USUTURE_VERIFY", "-fno-contracts", "-fplugin=missing", "-MMD", "-MF", "unit.d",
            "-MTunit.o", "-c", "unit.cc", "-o", "unit.o"]
    entry = {"directory": ".", "file": "unit.cc", "arguments": args}
    db.write_text(json.dumps([entry, {"directory": ".", "file": "skip.c", "command": "cc -c skip.c"}]))
    assert "1 skipped" in verify(str(db))
    assert not (build / "unit.o").exists()
    assert (build / "unit.d").read_text() == "unchanged"

    (root / db.name).write_text(json.dumps([{
        "directory": "build", "file": "unit.cc",
        "command": """fake-compiler @flags.rsp '-DLABEL="two words"' -DVALUE=1 unit.cc; touch sentinel"""
    }]))
    assert "1 C++" in verify("-Werror")
    assert not (build / "sentinel").exists()
    (root / db.name).unlink()

    bad = dict(entry, arguments=[a if a != "VALUE=1" else "VALUE=-4" for a in args])
    db.write_text(json.dumps([entry, bad]))
    output = verify("--compile-commands", str(db), expected=1)
    assert "actual: x = -4" in output and "2 C++ entries checked" in output, output
    db.write_text('[]')
    assert "no C++ translation units" in verify(expected=1)
    db.write_text('[{}]')
    assert "entry 1" in verify(expected=1)
    db.write_text('{')
    assert "suture:" in verify(expected=1)
