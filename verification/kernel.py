"""Rebuild the proofs, check the statement types and audit the imported declarations.

Python 3.10+ and the toolchain in lean/lean-toolchain. The --eight mode
does not import the large bit tables or any analytic estimates.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from audit import require

ROOT = Path(__file__).resolve().parents[1] / "lean"
PINNED = {
    "mathlib": "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf",
    "plausible": "a8bf4891aaf66ddc65658bd750547a9bf92d24e9",
    "LeanSearchClient": "bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c",
    "importGraph": "f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4",
    "proofwidgets": "b73b2425e20b658d63cd5ae2ed30be6348834470",
    "aesop": "ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2",
    "Qq": "18f91fdfbd847b5caa9f53cab0431d61a070bb7e",
    "batteries": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
    "Cli": "34f029c3662d55f9d83b8231c636030769aaa555",
}
TARGETS = ["Pollock", "Pollock.Conditional", "Pollock.Moment.Result", "Pollock.Companion",
           "Pollock.Gram.Result", "Pollock.Switch.Result", "Pollock.Table.Individual"]
SOURCES = [ROOT/"Pollock.lean", *sorted((ROOT/"Pollock").rglob("*.lean"))]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(?:sorry(?:Ax)?|admit|axiom|mkSorry|native_decide|ofReduceBool|"
                 r"ofReduceNat|trustCompiler|implemented_by|skipKernelTC|unsafe)\b")


def limit_jobs(n):
    """Limit the process and its children. Does not affect other sessions."""
    os.environ["LEAN_NUM_THREADS"] = str(n)
    if hasattr(os, "sched_getaffinity") and hasattr(os, "sched_setaffinity"):
        cpus = sorted(os.sched_getaffinity(0))
        os.sched_setaffinity(0, cpus[:n])
    elif os.name == "nt":
        import ctypes
        from ctypes import wintypes
        api = ctypes.WinDLL("kernel32", use_last_error=True)
        api.GetCurrentProcess.restype = wintypes.HANDLE
        handle = api.GetCurrentProcess()
        word = ctypes.c_size_t
        ptr = ctypes.POINTER(word)
        api.GetProcessAffinityMask.argtypes = [wintypes.HANDLE, ptr, ptr]
        api.SetProcessAffinityMask.argtypes = [wintypes.HANDLE, word]
        process, system = word(), word()
        if not api.GetProcessAffinityMask(handle, ctypes.byref(process), ctypes.byref(system)):
            raise ctypes.WinError(ctypes.get_last_error())
        allowed = [1 << i for i in range(process.value.bit_length()) if process.value & (1 << i)]
        if not api.SetProcessAffinityMask(handle, sum(allowed[:n])):
            raise ctypes.WinError(ctypes.get_last_error())


def invoke(cmd, live=False):
    p = subprocess.run(cmd, cwd=ROOT, text=True, encoding="utf-8", errors="replace",
                       stdout=None if live else subprocess.PIPE,
                       stderr=None if live else subprocess.STDOUT)
    if p.returncode:
        if p.stdout:
            print(p.stdout[-5000:], file=sys.stderr)
        p.check_returncode()
    return p.stdout or ""


def check_sources(sources):
    for f in sources:
        s = f.read_text(encoding="utf-8")
        require(BAD.search(s) is None, "forbidden source construct in "+f.name)
    manifest = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))
    revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(len(manifest["packages"]) == len(PINNED) and revisions.keys() == PINNED.keys(),
            "manifest package list")
    for package, revision in PINNED.items():
        require(revisions[package] == revision, "pin for "+package)
    print("PASS source scan and all dependency pins", flush=True)


def packages():
    version = invoke(["lake", "env", "lean", "--version"])
    tag = (ROOT/"lean-toolchain").read_text(encoding="ascii").strip().split(":v")[-1]
    require("version "+tag+"," in version, "unexpected Lean version")
    for name, rev in PINNED.items():
        git = ["git", "-C", str(ROOT/".lake/packages"/name)]
        require(invoke([*git, "rev-parse", "HEAD"]).strip() == rev, "checkout "+name)
        require(not invoke([*git, "status", "--porcelain", "--untracked-files=no"]).strip(),
                "edited tracked dependency files in "+name)
    print("PASS toolchain and all checkouts", flush=True)


def cache():
    names = set()
    for source in SOURCES:
        names.update(re.findall(r"^(?:public )?(?:meta )?import (Mathlib(?:\.[\w.]+)?)\b",
                                source.read_text(encoding="utf-8"), re.MULTILINE))
    require(names, "no mathlib dependencies")
    invoke(["lake", "exe", "cache", "get", *sorted(names)], live=True)


def proof_audit(path):
    src = path.read_text(encoding="utf-8")
    count = len(re.findall(r"^#print axioms ", src, re.M))
    out = invoke(["lake", "env", "lean", path.name])
    require(not re.search(r"\b(?:error|warning)(?:\([^)]*\))?:", out), path.name+" diagnostics")
    if path.stem == "AuditAll":
        matches = re.findall(r"^MODULE (\S+) (\d+) (\d+)\s*$", out, re.M)
        mods = {m for m, _, _ in matches}
        want = {".".join(x.relative_to(ROOT).with_suffix("").parts) for x in SOURCES}
        require(mods == want and len(matches) == len(want), ("missing/extra modules", mods ^ want))
        totals = [len(mods), sum(int(v) for _, v, _ in matches), sum(int(v) for _, _, v in matches)]
        require(f"PASS modules={totals[0]} declarations={totals[1]} theorems={totals[2]}" in out,
                "module audit summary")
        print("PASS AuditAll, modules %d, declarations %d, theorems %d" % tuple(totals), flush=True)
    elif path.stem == "AuditStatements":
        cases = src.count("\nexample :")
        require(cases >= 163 and not out.strip(), "literal statements")
        print("PASS", cases, "literal statement checks", flush=True)
    else:
        deps = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out)
        clean = out.count("does not depend on any axioms")
        require(count and len(deps)+clean == count, path.name+" missing checks")
        for names in deps:
            require(set(names.split(", ")) <= ALLOWED, (path.name, names))
        print("PASS", path.stem, count, "axiom reports", flush=True)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", choices=(1, 2), type=int, default=2)
    parser.add_argument("--eight", action="store_true", help="only build and check the short proof")
    parser.add_argument("--cache", action="store_true", help="fetch the imported mathlib cache first")
    parser.add_argument("--source-only", action="store_true", help="offline text check without Lake")
    args = parser.parse_args()
    checks = [ROOT/"AuditEight.lean"] if args.eight else sorted(ROOT.glob("Audit*.lean"))
    check_sources(SOURCES + checks)
    if args.source_only:
        return
    limit_jobs(args.jobs)
    packages()
    if args.cache:
        cache()
    targets = ["Pollock.PositiveEight"] if args.eight else TARGETS
    print("Building", *targets, flush=True)
    out = invoke(["lake", "build", *targets])
    warnings = re.findall(r"^warning(?:\([^)]*\))?: .+$", out, re.M)
    require(not warnings, warnings)
    print("PASS build without warnings", flush=True)
    reports = sum(proof_audit(path) for path in checks)
    print("PASS Lean checks,", reports, "individual axiom reports")


if __name__ == "__main__":
    main()
