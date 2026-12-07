# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that README.md reproduces the exact verbatim #print axioms output from Lean 4."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main() -> int:
    axioms_file = ROOT / "results" / "lean_axioms.txt"
    readme_file = ROOT / "README.md"
    if not axioms_file.exists():
        print(f"ERROR: missing {axioms_file}", file=sys.stderr)
        return 1
    if not readme_file.exists():
        print(f"ERROR: missing {readme_file}", file=sys.stderr)
        return 1

    raw = axioms_file.read_text(encoding="utf-8-sig").strip()
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip().startswith("'") or "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    if len(lines) < 56:
        print(f"ERROR: expected >= 56 audited Lean declarations, found {len(lines)}", file=sys.stderr)
        return 1

    forbidden = ("sorryAx", "Classical.choice", "_native", "Lean.ofReduceBool", "Lean.trustCompiler")
    for bad in forbidden:
        if bad in raw:
            print(f"ERROR: forbidden axiom/primitive {bad!r} found in {axioms_file}", file=sys.stderr)
            return 1

    readme = readme_file.read_text(encoding="utf-8")
    missing = [ln for ln in lines if ln not in readme]
    if missing:
        print(f"ERROR: {len(missing)} verbatim axiom lines missing from README.md:", file=sys.stderr)
        for m in missing[:10]:
            print(f"  MISSING: {m}", file=sys.stderr)
        return 1

    print(f"PASS: all {len(lines)} verbatim Lean 4 axiom lines verified in README.md (zero Classical.choice, zero sorryAx).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
