# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Generate `fixtures/pauli-doily-bridge-v2.json` and run the full dense-projector replay
across all 33 doilies (495 signed contexts) x 8 test states = 3,960 context/state pairs
(31,680 individual joint-outcome Born probabilities).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pauli_doily_bridge.oracle import (  # noqa: E402
    build_bridge_dataset,
    dense_projector_probs,
    standard_test_states,
)


def main() -> None:
    dataset = build_bridge_dataset()
    fixture_path = ROOT / "fixtures" / "pauli-doily-bridge-v2.json"
    fixture_path.write_text(json.dumps(dataset, indent=2) + "\n", encoding="utf-8", newline="\n")

    # Dense projector replay across all 33 doilies x 8 states
    states_by_n = {2: standard_test_states(2), 4: standard_test_states(4)}
    total_cases = 0
    total_probs = 0
    max_wrong_parity = 0.0
    max_norm_err = 0.0

    # Export exact reference probabilities for Moonlab WASM cross-check
    wasm_ref = {
        "canonical_fnv1a_64": dataset["canonical_fnv1a_64"],
        "states": {
            "2": list(states_by_n[2].keys()),
            "4": list(states_by_n[4].keys()),
        },
        "cases": [],
    }

    for doily in dataset["doilies"]:
        n = doily["qubits"]
        st_map = states_by_n[n]
        for st_name, vec in st_map.items():
            for line in doily["lines"]:
                wa, wb, wc = line["words"]
                res = dense_projector_probs(wa, wb, wc, vec, little_endian=True)
                assert res["sign"] == line["sign"], f"Sign mismatch on {doily['id']} {wa},{wb},{wc}"
                max_wrong_parity = max(max_wrong_parity, res["wrong_parity_mass"])
                max_norm_err = max(max_norm_err, abs(res["sum"] - 1.0))
                total_cases += 1
                total_probs += 8
                wasm_ref["cases"].append(
                    {
                        "doily_id": doily["id"],
                        "qubits": n,
                        "state": st_name,
                        "words": [wa, wb, wc],
                        "sign": line["sign"],
                        "outcomes": res["outcomes"],
                    }
                )

    assert max_wrong_parity < 1e-14
    assert max_norm_err < 1e-14

    results_dir = ROOT / "results"
    results_dir.mkdir(exist_ok=True)
    ref_path = results_dir / "dense_projector_reference.json"
    ref_path.write_text(json.dumps(wasm_ref) + "\n", encoding="utf-8", newline="\n")

    summary = {
        "engine": "python-numpy-dense-projectors",
        "canonical_fnv1a_64": dataset["canonical_fnv1a_64"],
        "total_balanced_cuts": dataset["summary"]["total_balanced_cuts"],
        "rank_histogram": dataset["summary"]["rank_histogram"],
        "total_doilies": dataset["summary"]["total_doilies_count"],
        "total_signed_doily_contexts": dataset["summary"]["total_signed_doily_contexts"],
        "projected_negative_line_histogram": dataset["summary"]["projected_negative_line_histogram"],
        "dense_replay_context_state_cases": total_cases,
        "dense_replay_joint_probabilities": total_probs,
        "max_wrong_parity_mass": max_wrong_parity,
        "max_normalization_error": max_norm_err,
        "witness_k_by_half": [
            {
                "doily_id": d["id"],
                "slots": d["slots"],
                "neg": d["negative_line_count"],
                "k": d["first_gauge_fixed_witness_k"],
            }
            for d in dataset["doilies"]
            if d["qubits"] == 4
        ],
    }
    summary_path = results_dir / "python_verify.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "witness_k_by_half"}, indent=2))
    print("Max witness k across 32 projected halves:", max(x["k"] for x in summary["witness_k_by_half"]))
    print("Witness k list:", [(x["slots"], x["k"]) for x in summary["witness_k_by_half"]])


if __name__ == "__main__":
    main()
