# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate or verify cryptographic SHA-256 manifest (`MANIFEST.sha256`) for release artifacts."""

from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]

TRACKED_FILES = [
    "dist/Donahue_2026_pauli_doily_bridge.pdf",
    "dist/arxiv_submission.tar.gz",
    "fixtures/pauli-doily-bridge-v2.json",
    "fixtures/tsotchke-30-repo-portfolio.json",
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/comparator.json",
    "lean/PauliDoilyBridge/PauliAlgebra.lean",
    "lean/PauliDoilyBridge/DoilyContextuality.lean",
    "lean/PauliDoilyBridge/EightQubitSplits.lean",
    "lean/PauliDoilyBridge/BridgeContracts.lean",
    "lean/PauliDoilyBridge/NonVacuity.lean",
    "lean/PauliDoilyBridge/AdversarialTests.lean",
    "lean/Challenge.lean",
    "lean/Solution.lean",
    "lean/PalomarChallenge.lean",
    "lean/PalomarSolution.lean",
    "lean/VerifyAxioms.lean",
    "rust/Cargo.toml",
    "rust/src/main.rs",
    "c/Makefile",
    "c/src/doily_bridge.c",
    "c/src/fuzz_doily.c",
    "src/pauli_doily_bridge/oracle.py",
    "scripts/generate_fixture_v2.py",
    "scripts/replay_moonlab_wasm.mjs",
    "third_party/moonlab/moonlab.js",
    "third_party/moonlab/moonlab.wasm",
    "results/lean_axioms.txt",
    "results/rust_verify.json",
    "results/c11_verify.json",
    "results/python_verify.json",
    "results/moonlab_wasm_replay.json",
    "results/moonlab_pilot_receipt.json",
    "results/spectroscopy_receipt.json",
]


def compute_lines() -> list[str]:
    lines = []
    for rel in TRACKED_FILES:
        p = ROOT / rel
        if not p.exists():
            raise FileNotFoundError(f"Missing tracked manifest file: {rel}")
        h = sha256(p.read_bytes()).hexdigest()
        lines.append(f"{h}  {rel}")
    return lines


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify", action="store_true", help="Verify existing MANIFEST.sha256")
    args = ap.parse_args()

    manifest = ROOT / "MANIFEST.sha256"
    current = compute_lines()
    if args.verify:
        if not manifest.exists():
            print("ERROR: MANIFEST.sha256 missing", file=sys.stderr)
            return 1
        recorded = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if recorded != current:
            print("ERROR: MANIFEST.sha256 mismatch!", file=sys.stderr)
            rec_map = {ln.split("  ", 1)[1]: ln.split("  ", 1)[0] for ln in recorded if "  " in ln}
            for ln in current:
                h, f = ln.split("  ", 1)
                if rec_map.get(f) != h:
                    print(f"  DIFF {f}: recorded={rec_map.get(f)} current={h}", file=sys.stderr)
            return 1
        print(f"PASS: MANIFEST.sha256 verified ({len(current)} artifacts).")
        return 0

    manifest.write_text("\n".join(current) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote MANIFEST.sha256 ({len(current)} artifacts).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
