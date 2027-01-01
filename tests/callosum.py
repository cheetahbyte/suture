"""Integration test against an external, unmodified Callosum source checkout."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


driver, source = sys.argv[1:]
headers = """
#include "core/run.hpp"
using namespace callosum;
using enum RunState;
"""
original = """
void exercise() {
    auto run = Run::admit(queued);
    run.transition_to(running);
    run.transition_to(waiting);
    run.transition_to(running);
    run.transition_to(completed);
    contract_assert(run.is_terminal());
    contract_assert(!run.can_transition_to(static_cast<RunState>(-1)));
}
void checked_transitions() {
    auto invalid = static_cast<RunState>(-1);
    contract_assert(Run::try_admit(invalid) == std::unexpected(RunError::unknown_state));
    auto run = Run::try_admit(running);
    contract_assert(run.has_value());
    auto result = run->try_transition_to(completed);
    contract_assert(result.has_value() && run->state() == completed);
    auto reopen = run->try_transition_to(running);
    contract_assert(reopen == std::unexpected(RunError::invalid_transition));
    contract_assert(run->state() == completed);
}
"""
revisioned = """
void exercise(RunId id) {
    auto run = Run::try_restore(id, Revision::initial(), queued);
    contract_assert(run.has_value());
    run->transition_to(running, run->revision());
    run->transition_to(waiting, run->revision());
    run->transition_to(running, run->revision());
    run->transition_to(completed, run->revision());
    contract_assert(run->is_terminal());
    auto reopen = run->try_transition_to(running, run->revision());
    contract_assert(reopen == std::unexpected(RunError::invalid_transition));
    contract_assert(run->state() == completed);
}
"""


def check(expected=None):
    result = subprocess.run([driver, "-p", root, "--json"], capture_output=True, text=True)
    stats = json.loads(result.stdout)
    assert result.returncode == int(bool(expected)), result.stderr
    assert stats["contract_violations"] == int(bool(expected)), result.stderr
    if expected:
        assert expected in result.stderr, result.stderr
    else:
        for name in ("exercise(", "Run::transition_to(", "Run::try_transition_to("):
            assert any(name in f["definition"] and f["status"] == "fully_verified"
                       for f in stats["functions"]), result.stderr
    for f in stats["functions"]:
        if f["status"] in ("unsupported", "partially_verified"):
            assert has_revision and any(name in f["definition"] for name in
                                        ("Run::admit(", "Run::try_admit(", "::generate(")), result.stderr


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    core = root / "core"
    core.mkdir()
    for path in (Path(source) / "core").glob("*.hpp"):
        shutil.copyfile(path, core / path.name)
    shutil.copyfile(Path(source) / "core/run.cpp", core / "run.cpp")
    entries = [
        {"directory": tmp, "file": file,
         "arguments": ["g++", "-I.", "-freflection", "-Werror", "-c", file]}
        for file in ("caller.cpp", "core/run.cpp")
    ]
    (root / "compile_commands.json").write_text(json.dumps(entries))
    caller = root / "caller.cpp"
    has_revision = "Revision expected_revision" in (core / "run.hpp").read_text()
    valid = headers + (revisioned if has_revision else original)
    caller.write_text(valid)
    check()
    transition = ("run->transition_to(completed, run->revision());" if has_revision
                  else "run.transition_to(completed);")
    caller.write_text(valid.replace(transition, transition + transition.replace("completed", "running")))
    check("precondition violation")
    caller.write_text(valid)
    for path in (core / "run.cpp", core / "run.hpp"):
        implementation = path.read_text()
        if "state_ = destination;" in implementation:
            path.write_text(implementation.replace("state_ = destination;", "state_ = RunState::failed;"))
            break
    else:
        raise AssertionError("Callosum state assignment not found")
    check("postcondition violation")
