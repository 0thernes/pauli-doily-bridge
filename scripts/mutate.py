#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Surgical source-code mutation testing suite (Build Standard B13).

1. Runs an unmutated baseline control (`M0_baseline_control`) asserting `pytest exit == 0`.
2. Creates 6 isolated single-defect mutants of `src/pauli_doily_bridge/oracle.py` inside a
   temporary directory (never touching the tracked workspace), executes `pytest` against
   each mutant, and asserts **genuine test assertion failure (`exit == 1`)** on 6/6 (100.0%).
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC_ORACLE = ROOT / "src" / "pauli_doily_bridge" / "oracle.py"

TEST_FILTER = (
    "test_two_qubit_doily_exact_invariants "
    "or test_eight_qubit_solid_and_all_35_cuts "
    "or test_cross_engine_fnv1a_parity_and_receipts "
    "or test_mutation_controls_sign_flip_and_drop_line"
)

MUTANTS: tuple[tuple[str, str, str], ...] = (
    (
        "M1_flip_cyclic_phase",
        "    if (a, b) in ((1, 2), (2, 3), (3, 1)):\n        return 1",
        "    if (a, b) in ((1, 2), (2, 3), (3, 1)):\n        return 3",
    ),
    (
        "M2_corrupt_clash_indicator",
        "    return 1 if (a != 0 and b != 0 and a != b) else 0",
        "    return 1 if (a != 0 and b != 0 and a == b) else 0",
    ),
    (
        "M3_drop_triple_minus_sign",
        "    return -1 if (ph % 4) == 2 else 1",
        "    return 1",
    ),
    (
        "M4_invert_commutation_parity",
        "    return (cl & 1) == 0",
        "    return (cl & 1) == 1",
    ),
    (
        "M5_corrupt_doily_violation_xor",
        "        misses += ((ba ^ bb ^ bc) != neg).astype(np.uint8)",
        "        misses += ((ba ^ bb ^ bc) == neg).astype(np.uint8)",
    ),
    (
        "M6_corrupt_fnv1a_prime",
        "        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF",
        "        h = (h * 0x100000001B5) & 0xFFFFFFFFFFFFFFFF",
    ),
)


def _run_suite_with_source(source: str, temp_base: str | None) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory(dir=temp_base) as td:
        td_path = Path(td)
        pkg = td_path / "pauli_doily_bridge"
        pkg.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / "src" / "pauli_doily_bridge" / "__init__.py", pkg / "__init__.py")
        shutil.copy2(ROOT / "src" / "pauli_doily_bridge" / "qq_exact_data.py", pkg / "qq_exact_data.py")
        (pkg / "oracle.py").write_text(source, encoding="utf-8", newline="\n")

        env = os.environ.copy()
        env["PYTHONPATH"] = f"{td_path}{os.pathsep}{ROOT}"
        return subprocess.run(
            [
                sys.executable,
                "-m",
                "pytest",
                "-x",
                "-q",
                "-o",
                "addopts=",
                "-k",
                TEST_FILTER,
                "tests/test_bridge.py",
            ],
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )


def main() -> int:
    original = SRC_ORACLE.read_text(encoding="utf-8")
    temp_base: str | None = None

    # Mandatory baseline control: unmutated copy MUST pass with exit code 0
    base = _run_suite_with_source(original, temp_base)
    if base.returncode != 0:
        print(f"ERROR: baseline control failed (exit={base.returncode}):\n{base.stdout}\n{base.stderr}", file=sys.stderr)
        return 2
    print("[CONTROL] M0_unmutated_baseline PASS (pytest exit=0)")

    killed = 0
    for name, target, replacement in MUTANTS:
        if target not in original:
            print(f"ERROR: mutant target for {name} not found in oracle.py", file=sys.stderr)
            return 2
        mutated = original.replace(target, replacement, 1)
        proc = _run_suite_with_source(mutated, temp_base)
        if proc.returncode == 1:
            killed += 1
            print(f"[KILLED]  {name} (pytest exit=1 — genuine assertion failure)")
        else:
            print(
                f"[INVALID] {name} returned pytest exit={proc.returncode} (expected 1):\n{proc.stdout}\n{proc.stderr}",
                file=sys.stderr,
            )

    print(f"Mutation testing summary: {killed}/{len(MUTANTS)} killed ({100.0 * killed / len(MUTANTS):.1f}%)")
    return 0 if killed == len(MUTANTS) else 1


if __name__ == "__main__":
    raise SystemExit(main())
