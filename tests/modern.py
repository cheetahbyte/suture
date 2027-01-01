import json
from pathlib import Path
import subprocess
import sys
import tempfile


driver = sys.argv[1]
source = Path(__file__).with_suffix(".cpp").read_text()


def verify(code, *flags, status=0):
    (root / "unit.cpp").write_text(code)
    result = subprocess.run([driver, "-p", root, "--json", *flags], capture_output=True, text=True)
    assert result.returncode == status, result.stderr
    return json.loads(result.stdout), result.stderr


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": tmp, "file": "unit.cpp",
        "arguments": ["g++", "-freflection", "-Werror", "-c", "unit.cpp"]
    }]))
    stats, _ = verify(source, "--unverified=error")
    assert stats["functions_analyzed"] == stats["fully_verified"] >= 7

    report, diagnostics = verify(source.replace("phase_ = next;", "phase_ = idle;"), status=1)
    assert report["contract_violations"] == 1 and "postcondition violation" in diagnostics
    report, diagnostics = verify(source.replace("session.phase() == stopped);",
                                                "session.phase() == stopped); session.advance(active);"),
                                 "--violations=warn")
    assert report["violated"] == 1 and "warning: precondition violation" in diagnostics

    report, diagnostics = verify("""
enum class Flag : unsigned char { yes, no };
bool named(const Flag x) post (r: r) { return x == Flag::yes || x == Flag::no; }
""", status=1)
    assert report["contract_violations"] == 1 and "postcondition violation" in diagnostics

    unsupported = """
int read(int *p) { return *p; }
int partial(int x) { contract_assert(x == x); return x << 1; }
"""
    report, diagnostics = verify(unsupported, "--unverified=warn")
    assert report["unsupported"] == report["partially_verified"] == 1
    assert "warning: unverified" in diagnostics and report["unsupported_constructs"]
    verify(unsupported, "--unverified=error", status=1)
    _, diagnostics = verify(unsupported + "int g(int unused){return 1;}",
                            "--unverified=warn", "-Wunused-parameter", status=1)
    assert "unused parameter" in diagnostics and "warning: unverified" in diagnostics
