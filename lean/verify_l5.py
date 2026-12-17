#!/usr/bin/env python3
"""Check the source manifest or replay a zero-Lake stock Lean 4.33.1 build."""
import argparse
import graphlib
import hashlib
import os
from pathlib import Path
import re
import resource
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
GRAPH = "FormalConjecturesForMathlib.Combinatorics.SimpleGraph."
OFFICIAL = {
    GRAPH + "Decomposition": "86bf339ad988733c67e443e7fc922bbc278fc48871f7e9ba515f0659d8fceff2",
}
FOCUS = ["AuditBound5_8", "RefereeAudit"]
COUNT = 12
TOTAL = 21
LIBS = {"Mathlib", "Lean", "Init", "Std", "Aesop", "Batteries", "Qq"}
AXIOM_PAT = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]+)\]", re.S)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|postulate|native_decide|nativeDecide|unsafe|extern|"
    r"implemented_by|ofReduce\w*|trustCompiler|reduceBool|reduceNat|partial|opaque|"
    r"elab|run_tac|run_cmd|initialize|builtin_initialize|addDecl|mkSorry|mkSyntheticSorry|"
    r"nonrec|unhygienic|meta|bv_decide|exact\?|evalExpr|evalConst|lcProof)\b|"
    r"#(?:eval|reduce|compile|exit|run|guard_msgs)\b|\+native\b"
)

ALLOWED_PROOF_OPTIONS_RE = re.compile(
    r"^set_option\s+maxHeartbeats\s+\d+(?:\s+in)?$"
)
ALLOWED_AUDIT_OPTIONS_RE = re.compile(
    r"^set_option\s+(?:"
    r"maxHeartbeats\s+\d+|"
    r"pp\.(?:fieldNotation|funBinderTypes|piBinderTypes|all)\s+(?:true|false)"
    r")(?:\s+in)?$"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            elif text[i:i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i:i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            else:
                out.append(text[i])
                i += 1
    require(depth == 0, "Unclosed Lean block comment")
    return "".join(out)


def parse_axioms(text: str) -> set[tuple[str, tuple[str, ...]]]:
    found = set()
    for m in AXIOM_PAT.finditer(text):
        thm = m.group(1).strip()
        axs = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
        require(set(axs) <= ALLOWED_AXIOMS, f"Disallowed axioms for {thm}: {set(axs) - ALLOWED_AXIOMS}")
        found.add((thm, axs))
    return found


def inventory(name: str) -> tuple[dict[str, str], dict[str, str]]:
    local = {}
    upstream = {}
    for line in (HERE / name).read_text(encoding="utf-8").splitlines():
        sha, relative = line.split("  ")
        if re.fullmatch(r"src/[\w]+\.lean", relative):
            require(relative not in local, f"Duplicate local source entry: {relative}")
            local[relative] = sha
        elif re.fullmatch(r"FormalConjecturesForMathlib/[\w/]+\.lean", relative):
            mod = relative[:-5].replace("/", ".")
            require(mod not in upstream, f"Duplicate upstream source entry: {relative}")
            upstream[mod] = sha
        else:
            require(False, f"Invalid source entry: {relative}")
    return local, upstream


def scan_source(path: Path, is_audit: bool):
    text = path.read_text(encoding="utf-8")
    stripped = strip_lean_comments(text)
    m1 = BANNED_RE.search(stripped)
    require(m1 is None, f"Banned token (code) in {path.name}: {m1}")
    m2 = BANNED_RE.search(text)
    require(m2 is None, f"Banned token (raw) in {path.name}: {m2}")
    opt_re = ALLOWED_AUDIT_OPTIONS_RE if is_audit else ALLOWED_PROOF_OPTIONS_RE
    for line in stripped.splitlines():
        s = line.strip()
        if s.startswith("set_option"):
            require(opt_re.match(s) is not None, f"Disallowed set_option in {path.name}: {s}")
    return stripped


def sources() -> list[tuple[str, Path]]:
    local_map, upstream_map = inventory("SOURCES_SHA256.txt")
    require(upstream_map == OFFICIAL, f"Upstream manifest mismatch: {upstream_map}")
    files = {}
    for rel, sha in local_map.items():
        path = HERE / rel
        require(path.is_file() and not path.is_symlink(), f"Missing or link: {rel}")
        require(file_sha256(path) == sha, f"Hash mismatch: {rel}")
        require(path.stem not in files, f"Duplicate module: {path.stem}")
        files[path.stem] = path
    require(set(files.values()) == set((HERE / "src").rglob("*.lean")), "Source inventory mismatch")
    require(len(files) == TOTAL, f"Expected {TOTAL} local source files, found {len(files)}")

    deps = {}
    for name, f in sorted(files.items()):
        stripped = scan_source(f, is_audit=(name in FOCUS))
        imports = re.findall(
            r"^[ \t]*(?:public[ \t]+)?import[ \t]+(?:all[ \t]+)?([\w.]+)",
            stripped,
            re.MULTILINE,
        )
        deps[name] = [x for x in imports if x.split(".")[0] not in LIBS and x not in OFFICIAL]
        require(set(deps[name]) <= files.keys(), f"Missing dependency for {name}: {deps[name]}")

    order = list(graphlib.TopologicalSorter(deps).static_order())
    return [(name, files[name]) for name in order]


def build(tmp: Path, modules: list[tuple[str, Path]], expected: set[tuple[str, tuple[str, ...]]], jobs: int, skip_leanchecker: bool):
    require(1 <= jobs <= 2, f"Cap --jobs to 1..2 (got {jobs})")
    fc_env = os.environ.get("FORMAL_CONJECTURES_DIR")
    require(fc_env, "Set FORMAL_CONJECTURES_DIR to a prepared formal-conjectures checkout")
    root = Path(fc_env).expanduser().resolve(strict=True)
    compiler = shutil.which(os.environ.get("LEAN_BIN", "lean"))
    require(compiler, "Set LEAN_BIN to a stock Lean 4.33.1 executable")
    checker_env = os.environ.get("LEANCHECKER_BIN")
    checker = shutil.which(checker_env) if checker_env else str(Path(compiler).resolve().parent / "leanchecker")

    obj = tmp / "lib"
    obj.mkdir()
    libraries = sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))
    require(any((d / "Mathlib.olean").is_file() for d in libraries), "Prepare Mathlib oleans first")

    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *libraries]))

    version = subprocess.check_output([compiler, "--version"], env=env, text=True)
    require(version.startswith("Lean (version 4.33.1,") and "819816b2e" in version, version)

    queue = []
    for mod, sha in OFFICIAL.items():
        f = root / (mod.replace(".", "/") + ".lean")
        require(f.is_file(), f"Missing upstream module: {f}")
        require(file_sha256(f) == sha, f"Upstream hash mismatch: {mod}")
        scan_source(f, is_audit=False)
        queue.append((mod, f))

    seen = set()
    t0 = time.monotonic()
    for name, f in queue + modules:
        dest = obj / (name.replace(".", "/") + ".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        base = root if name in OFFICIAL else f.parent
        cmd = [compiler, "-t0", f"-j{jobs}", "-DwarningAsError=true", f"--root={base}", "-o", str(dest), str(f)]
        mt0 = time.monotonic()
        res = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True)
        dt = time.monotonic() - mt0
        output = res.stdout + res.stderr
        require(res.returncode == 0 and dest.is_file(), f"FAIL {name}:\n$ {shlex.join(cmd)}\n{output}")
        if name in FOCUS:
            found = parse_axioms(output)
            require(found, f"No axiom lines found in {name}")
            for entry in found:
                require(entry in expected and entry not in seen, f"Unexpected audit entry in {name}: {entry}")
                seen.add(entry)
                print(f"'{entry[0]}' depends on axioms: [{', '.join(entry[1])}]", flush=True)
        print(f"  OK {name:60s} {dt:6.2f}s", flush=True)

    require(seen == expected, f"Missing audit entries: {sorted(expected - seen)}")

    if not skip_leanchecker:
        require(Path(checker).is_file(), f"Set LEANCHECKER_BIN to stock leanchecker (not found: {checker})")
        for target in FOCUS:
            lt0 = time.monotonic()
            res = subprocess.run([checker, "--fresh", target], cwd=tmp, env=env, capture_output=True, text=True)
            ldt = time.monotonic() - lt0
            require(res.returncode == 0, f"FAIL leanchecker --fresh {target}:\n{res.stdout}{res.stderr}")
            print(f"  OK leanchecker --fresh {target:40s} {ldt:6.2f}s", flush=True)

    total = time.monotonic() - t0
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    rss_gb = ru.ru_maxrss / (1024 ** 3) if sys.platform == "darwin" else ru.ru_maxrss / (1024 ** 2)
    print(f"PASS: {len(queue)} upstream + {len(modules)} local modules, {len(seen)} audited declarations in {total:.2f}s (peak RSS {rss_gb:.2f} GB)")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sources-only", action="store_true", help="check hashes, tokens, import order and receipt without compiling")
    cli.add_argument("--jobs", type=int, default=2, help="Lean worker threads (1 or 2)")
    cli.add_argument("--skip-leanchecker", action="store_true", help="skip leanchecker --fresh replay")
    args = cli.parse_args()

    modules = sources()
    receipt = (HERE / "KERNEL_AUDIT_RECEIPT.txt").read_text(encoding="utf-8")
    expected = parse_axioms(receipt)
    require(len(expected) == COUNT, f"Invalid receipt axiom count (expected {COUNT}, found {len(expected)})")
    print(f"Source hashes ({len(OFFICIAL)} upstream + {len(modules)} local = {len(OFFICIAL) + len(modules)} files), banned-token scan, import order and {COUNT} recorded axiom lists checked.")
    if not args.sources_only:
        with tempfile.TemporaryDirectory(dir=HERE) as folder:
            build(Path(folder), modules, expected, jobs=args.jobs, skip_leanchecker=args.skip_leanchecker)


if __name__ == "__main__":
    main()
