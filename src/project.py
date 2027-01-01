import json
import os
import shlex
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path


CPP_SUFFIXES = {".cc", ".cp", ".cpp", ".cxx", ".c++", ".cppm", ".ixx", ".ii"}
WITH_VALUE = {
    "-I", "-D", "-U", "-isystem", "-iquote", "-idirafter", "-include", "-imacros",
    "-isysroot", "--sysroot", "-iprefix", "-iwithprefix", "-iwithprefixbefore",
    "-arch", "-x",
}
SKIP_VALUE = {
    "-o", "-MF", "-MT", "-MQ", "-MJ", "-B", "-L", "-l", "-Xclang", "-Xpreprocessor",
    "-Xassembler", "-Xlinker", "-target", "-include-pch", "-dependency-file",
}
LANGUAGE_FLAGS = (
    "abi-version", "aligned-new", "char8_t", "charsets", "reflection", "modules", "concepts", "coroutines",
    "access-control", "implicit-constexpr", "constexpr-cache-depth", "constexpr-depth",
    "constexpr-loop-limit", "constexpr-ops-limit", "constexpr-fp-except", "modules-ts",
    "exceptions", "exec-charset", "extended-identifiers", "fast-math", "gnu-keywords",
    "input-charset", "ms-extensions", "openmp", "pack-struct", "permissive", "pic",
    "pie", "rtti", "short-enums", "short-wchar", "signed-char", "template-depth",
    "unsigned-char", "visibility", "wchar", "wide-exec-charset",
)


def database_path(args):
    for i, arg in enumerate(args):
        if arg in ("-p", "--project", "--compile-commands"):
            if i + 1 == len(args) or args[i + 1].startswith("-"):
                raise ValueError(f"expected a build directory or compile_commands.json after {arg}")
            path = Path(args[i + 1])
            del args[i:i + 2]
            break
        if arg.startswith("--compile-commands=") or Path(arg).name == "compile_commands.json":
            path = Path(args.pop(i).removeprefix("--compile-commands="))
            break
    else:
        raise ValueError("expected a compilation database")
    if path.is_dir():
        local = path / "compile_commands.json"
        fallback = path / "build/compile_commands.json"
        path = fallback if not local.is_file() and fallback.is_file() else local
    if not path.is_file():
        raise ValueError(f"{path} not found. Configure CMake with -DCMAKE_EXPORT_COMPILE_COMMANDS=ON")
    return path.absolute()


def expand_response_files(args, directory, stack=()):
    for arg in args:
        if not arg.startswith("@"):
            yield arg
            continue
        path = (directory / arg[1:]).resolve()
        if path in stack or len(stack) >= 16:
            raise ValueError(f"recursive response file: {path}")
        yield from expand_response_files(shlex.split(path.read_text()), directory, (*stack, path))


def compile_flags(entry, directory, source):
    args = entry.get("arguments")
    if args is None and isinstance(entry.get("command"), str):
        args = shlex.split(entry["command"])
    if not isinstance(args, list) or not args or not all(isinstance(a, str) for a in args):
        raise ValueError("expected a command string or a non-empty arguments array")

    # Only import compiler settings. Suture owns the executable, plugin and output mode.
    flags = []
    language = None
    tokens = iter(expand_response_files(args[1:], directory))
    for arg in tokens:
        if arg in SKIP_VALUE or arg in WITH_VALUE:
            value = next(tokens, None)
            if value is None:
                raise ValueError(f"missing value for {arg}")
            if arg in SKIP_VALUE:
                continue
            if arg == "-x":
                language = value
            elif arg in ("-D", "-U") and value.split("=")[0] == "SUTURE_VERIFY":
                continue
            else:
                flags.extend([arg, value])
        elif arg.startswith("-x"):
            language = arg[2:]
        elif arg.startswith(("-D", "-U")) and arg[2:].split("=")[0] == "SUTURE_VERIFY":
            continue
        elif arg.startswith(("-Wp,", "-Wa,", "-Wl,")):
            continue
        elif arg.startswith("-std=gnu++"):
            flags.append("-std=gnu++26")
        elif arg.startswith(("-I", "-D", "-U", "-isystem", "-iquote", "-idirafter",
                             "-include", "-imacros", "-isysroot", "--sysroot=", "-m", "-O", "-W")):
            flags.append(arg)
        elif arg in ("-pthread", "-nostdinc", "-nostdinc++", "-undef", "-pedantic", "-pedantic-errors"):
            flags.append(arg)
        elif arg.startswith("-f"):
            name = arg[2:].removeprefix("no-").lower().split("=")[0]
            if name in LANGUAGE_FLAGS:
                flags.append(arg)

    if language in (None, "none"):
        if source.suffix != ".C" and source.suffix.lower() not in CPP_SUFFIXES:
            return None
        language = "c++-cpp-output" if source.suffix == ".ii" else "c++"
    if language not in ("c++", "c++-cpp-output"):
        return None
    return ["-x", language, *flags]


def project(args, jobs):
    database = database_path(args)
    try:
        entries = json.loads(database.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"{database}: {exc}") from exc
    if not isinstance(entries, list):
        raise ValueError(f"{database}: expected a JSON array")
    checked = failed = skipped = 0
    for index, entry in enumerate(entries, 1):
        try:
            if not isinstance(entry, dict) or not all(
                isinstance(entry.get(k), str) and entry[k] for k in ("directory", "file")
            ):
                raise ValueError("expected non-empty directory and file fields")
            directory = database.parent / entry["directory"]
            source = directory / entry["file"]
            flags = compile_flags(entry, directory, source)
            if flags is None:
                skipped += 1
                continue
            checked += 1
            print(f"[{index}/{len(entries)}] {source}", file=sys.stderr, flush=True)
            jobs.append((directory, [*flags, *args, str(source)]))
        except (ValueError, OSError) as exc:
            print(f"suture: {database} entry {index}: {exc}", file=sys.stderr)
            failed += 1
    if not checked:
        raise ValueError(f"no C++ translation units in {database}")
    return failed, skipped


def coverage(log, output):
    keys = ("fully_verified", "partially_verified", "unsupported", "violated")
    status, violations, issues_by_function = {}, Counter(), {}
    for line in log.read_text().splitlines():
        function, outcome, count, *issues = line.split("\t")
        status[function] = max(status.get(function, 0), keys.index(outcome))
        violations[function] = max(violations[function], int(count))
        issues_by_function.setdefault(function, set()).update(issues)
    counts = Counter(status.values())
    report = {"functions_analyzed": len(status)}
    report.update({name: counts[i] for i, name in enumerate(keys)})
    report["contract_violations"] = sum(violations.values())
    reasons = Counter(issue for issues in issues_by_function.values() for issue in sorted(issues))
    for key, value in report.items():
        print(f"{key.replace('_', ' ').capitalize()}: {value}", file=sys.stderr)
    report["unsupported_constructs"] = dict(reasons)
    if reasons:
        print("Unsupported constructs:", file=sys.stderr)
        for reason, count in reasons.most_common():
            print(f"  {reason}: {count}", file=sys.stderr)
    if output:
        report["functions"] = [
            {"definition": name, "status": keys[status[name]], "violations": violations[name],
             "unsupported_constructs": sorted(issues_by_function[name])}
            for name in sorted(status)
        ]
        data = json.dumps(report, indent=2)
        if output == "-":
            print(data)
        else:
            Path(output).write_text(data + "\n")


def run(driver, args):
    env = os.environ.copy()
    output = None
    for option in args.copy():
        name, _, value = option.partition("=")
        if name in ("--unverified", "--violations"):
            if value not in ("warn", "error"):
                raise ValueError(f"{name} expects warn or error")
            env["SUTURE_" + name[2:].upper()] = value
        elif name == "--json":
            output = value or "-"
        else:
            continue
        args.remove(option)

    jobs = []
    batch = not args or args == ["-Werror"] or any(
        a in ("-p", "--project", "--compile-commands") or a.startswith("--compile-commands=")
        or Path(a).name == "compile_commands.json" for a in args)
    if batch:
        if "-Werror" not in args:
            env.setdefault("SUTURE_UNVERIFIED", "warn")
        if not args or args == ["-Werror"]:
            args[:0] = ["-p", "."]
        failed, skipped = project(args, jobs)
    else:
        failed = 0
        jobs.append((Path.cwd(), args))

    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "coverage"
        log.touch()
        env["SUTURE_LOG"] = str(log)
        env["SUTURE_INDEX"] = str(Path(tmp) / "index")
        stdin = sys.stdin.buffer.read() if "-" in args else None
        retry = set()
        for phase in ("index", "resolve", "verify"):
            for index, (directory, flags) in enumerate(jobs):
                if phase == "resolve" and index not in retry:
                    continue
                marker = Path(tmp) / str(index)
                try:
                    result = subprocess.run([driver, *flags], cwd=directory, input=stdin,
                                            env=dict(env, SUTURE_PHASE="verify" if phase == "verify" else "index",
                                                     SUTURE_RETRY=str(marker)),
                                            stderr=None if phase == "verify" else subprocess.DEVNULL)
                    if marker.exists():
                        retry.add(index)
                except OSError as exc:
                    if phase == "verify":
                        print(f"suture: {directory}: {exc}", file=sys.stderr)
                        failed += 1
                    continue
                if phase == "verify" and result.returncode:
                    failed += 1
        if batch:
            print(f"suture: {len(jobs)} C++ entries checked, {failed} failed, {skipped} skipped", file=sys.stderr)
        coverage(log, output)
    return int(failed != 0)


if __name__ == "__main__":
    try:
        sys.exit(run(sys.argv[1], sys.argv[2:]))
    except (ValueError, OSError) as exc:
        sys.exit(f"suture: {exc}")
