#!/usr/bin/env python3
"""Verify that README.md contains verbatim #print axioms output matching live Lean 4.36.0
and strictly within {propext, Classical.choice, Quot.sound} with zero sorryAx/native_decide."""
from __future__ import annotations

import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

def normalize_axiom_records(raw_stdout: str) -> list[str]:
    records: list[str] = []
    for raw in raw_stdout.splitlines():
        s = raw.strip()
        if not s:
            continue
        if s.startswith("'"):
            records.append(s)
        elif records:
            records[-1] = records[-1] + " " + s
        else:
            records.append(s)
    return records

def main() -> int:
    env = os.environ.copy()
    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    lake_exe = shutil.which("lake", path=env.get("PATH")) or "lake"
    proc = subprocess.run(
        [lake_exe, "env", "lean", "VerifyAxioms.lean"],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("VerifyAxioms.lean failed:\n", proc.stdout, proc.stderr, file=sys.stderr)
        return 1
    records = normalize_axiom_records(proc.stdout)
    if not records:
        print("No #print axioms output from VerifyAxioms.lean", file=sys.stderr)
        return 1

    theorem_count = 0
    for rec in records:
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", rec)
        if m:
            theorem_count += 1
            thm, ax_str = m.group(1), m.group(2)
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            bad = (axs - ALLOWED) | (axs & FORBIDDEN)
            if bad:
                print(f"FORBIDDEN AXIOM on {thm}: {sorted(bad)}", file=sys.stderr)
                return 1
        elif re.match(r"^'([^']+)' does not depend on any axioms$", rec):
            theorem_count += 1
        else:
            print(f"Unexpected VerifyAxioms output record: {rec}", file=sys.stderr)
            return 1

    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    readme_norm = re.sub(r"\s+", " ", readme)
    missing = [rec for rec in records if re.sub(r"\s+", " ", rec) not in readme_norm]
    if missing:
        print(f"README.md missing {len(missing)} verbatim axiom records, e.g. {missing[0]}", file=sys.stderr)
        return 1

    print(f"OK: {theorem_count} headline theorems audited strictly within {sorted(ALLOWED)} and verbatim-matched in README.md.")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
