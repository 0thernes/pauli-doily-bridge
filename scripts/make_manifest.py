#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate or verify cryptographic SHA-256 manifests (`MANIFEST.sha256` and `data/MANIFEST.sha256`)."""

from __future__ import annotations

import argparse
import sys
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

DATA_FILES: tuple[str, ...] = (
    "data/quasi_quadric_exact_certs.json",
    "fixtures/pauli-doily-bridge-v2.json",
    "fixtures/tsotchke-30-repo-portfolio.json",
    "results/lean_axioms.txt",
    "results/rust_verify.json",
    "results/c11_verify.json",
    "results/python_verify.json",
    "results/moonlab_wasm_replay.json",
    "results/saniga_plates_moonlab_replay.json",
    "results/frontier_doilies_moonlab_replay.json",
    "results/ovoid_splits_moonlab_replay.json",
    "results/moonlab_pilot_receipt.json",
    "results/spectroscopy_receipt.json",
    "results/citations_verified.json",
)

TRACKED_FILES: tuple[str, ...] = (
    "dist/Donahue_2026_pauli_doily_bridge.pdf",
    "dist/arxiv_submission.tar.gz",
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/comparator.json",
    "lean/PauliDoilyBridge/PauliAlgebra.lean",
    "lean/PauliDoilyBridge/DoilyContextuality.lean",
    "lean/PauliDoilyBridge/EightQubitSplits.lean",
    "lean/PauliDoilyBridge/BridgeContracts.lean",
    "lean/PauliDoilyBridge/SanigaGeometries.lean",
    "lean/PauliDoilyBridge/UniversalDoiliesData.lean",
    "lean/PauliDoilyBridge/UniversalDoilies.lean",
    "lean/PauliDoilyBridge/UniversalRealSolids.lean",
    "lean/PauliDoilyBridge/OvoidSplitsAG23.lean",
    "lean/PauliDoilyBridge/NonadS10Decad.lean",
    "lean/PauliDoilyBridge/QuasiQuadricExactData.lean",
    "lean/PauliDoilyBridge/QuasiQuadricExact.lean",
    "lean/PauliDoilyBridge/NonVacuity.lean",
    "lean/PauliDoilyBridge/AdversarialTests.lean",
    "lean/Challenge.lean",
    "lean/Solution.lean",
    "lean/PalomarChallenge.lean",
    "lean/PalomarSolution.lean",
    "lean/VerifyAxioms.lean",
    "rust/Cargo.toml",
    "rust/src/main.rs",
    "rust/src/qq_exact_data.rs",
    "c/Makefile",
    "c/src/doily_bridge.c",
    "c/src/qq_exact_data.h",
    "c/src/fuzz_doily.c",
    "c/src/libfuzzer_doily.c",
    "src/pauli_doily_bridge/oracle.py",
    "src/pauli_doily_bridge/qq_exact_data.py",
    "reference/naive_oracle.py",
    "scripts/generate_fixture_v2.py",
    "scripts/moonlab_abi_canary.mjs",
    "scripts/replay_moonlab_wasm.mjs",
    "scripts/replay_saniga_plates_wasm.mjs",
    "scripts/replay_frontier_moonlab_wasm.mjs",
    "scripts/replay_ovoid_splits_moonlab_wasm.mjs",
    "scripts/mutate.py",
    "site/assets/saniga-layouts.js",
    "third_party/moonlab/moonlab.js",
    "third_party/moonlab/moonlab.wasm",
    *DATA_FILES,
)


def compute_lines(paths: tuple[str, ...]) -> list[str]:
    lines: list[str] = []
    for rel in paths:
        p = ROOT / rel
        if not p.exists():
            raise FileNotFoundError(f"Missing tracked manifest file: {rel}")
        h = sha256(p.read_bytes()).hexdigest()
        lines.append(f"{h}  {rel}")
    return lines


def verify_manifest(manifest: Path, expected: list[str]) -> bool:
    if not manifest.exists():
        print(f"ERROR: {manifest.relative_to(ROOT)} missing", file=sys.stderr)
        return False
    recorded = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if recorded != expected:
        print(f"ERROR: {manifest.relative_to(ROOT)} mismatch!", file=sys.stderr)
        rec_map = {ln.split("  ", 1)[1]: ln.split("  ", 1)[0] for ln in recorded if "  " in ln}
        for ln in expected:
            h, f = ln.split("  ", 1)
            if rec_map.get(f) != h:
                print(f"  DIFF {f}: recorded={rec_map.get(f)} current={h}", file=sys.stderr)
        return False
    print(f"PASS: {manifest.relative_to(ROOT)} verified ({len(expected)} artifacts).")
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify", action="store_true", help="Verify MANIFEST.sha256 and data/MANIFEST.sha256")
    args = ap.parse_args()

    root_manifest = ROOT / "MANIFEST.sha256"
    data_manifest = ROOT / "data" / "MANIFEST.sha256"
    root_lines = compute_lines(TRACKED_FILES)
    data_lines = compute_lines(DATA_FILES)

    if args.verify:
        ok1 = verify_manifest(root_manifest, root_lines)
        ok2 = verify_manifest(data_manifest, data_lines)
        return 0 if (ok1 and ok2) else 1

    data_manifest.parent.mkdir(parents=True, exist_ok=True)
    root_manifest.write_text("\n".join(root_lines) + "\n", encoding="utf-8", newline="\n")
    data_manifest.write_text("\n".join(data_lines) + "\n", encoding="utf-8", newline="\n")
    print(f"Wrote MANIFEST.sha256 ({len(root_lines)} files) and data/MANIFEST.sha256 ({len(data_lines)} datasets).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
