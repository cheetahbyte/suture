"""Integration test against an external, unmodified Callosum source checkout."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


driver, source = sys.argv[1:]


def check(expected=None):
    result = subprocess.run([driver, "-p", root, "--unverified=error", "--json"],
                            capture_output=True, text=True)
    stats = json.loads(result.stdout)
    assert result.returncode == int(bool(expected)), result.stderr
    assert stats["unsupported"] == stats["partially_verified"] == 0, result.stderr
    assert stats["contract_violations"] == int(bool(expected)), result.stderr
    if expected:
        assert expected in result.stderr, result.stderr


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    core = root / "core"
    core.mkdir()
    for name in ("run.hpp", "run.cpp"):
        shutil.copyfile(Path(source) / "core" / name, core / name)
    entries = [
        {"directory": tmp, "file": file,
         "arguments": ["g++", "-I.", "-freflection", "-Werror", "-c", file]}
        for file in ("caller.cpp", "core/run.cpp")
    ]
    (root / "compile_commands.json").write_text(json.dumps(entries))
    caller = root / "caller.cpp"
    valid = """
#include "core/run.hpp"
using namespace callosum;
using enum RunState;
void exercise() {
    auto run = Run::admit(queued);
    run.transition_to(running);
    run.transition_to(waiting);
    run.transition_to(running);
    run.transition_to(completed);
    contract_assert(run.is_terminal());
    contract_assert(!run.can_transition_to(static_cast<RunState>(-1)));
}
"""
    caller.write_text(valid)
    check()
    caller.write_text(valid.replace("run.transition_to(completed);",
                                    "run.transition_to(completed); run.transition_to(running);"))
    check("precondition violation")
    caller.write_text(valid)
    for path in core.iterdir():
        original = path.read_text()
        if "state_ = destination;" in original:
            path.write_text(original.replace("state_ = destination;", "state_ = RunState::failed;"))
            break
    else:
        raise AssertionError("Callosum state assignment not found")
    check("postcondition violation")
