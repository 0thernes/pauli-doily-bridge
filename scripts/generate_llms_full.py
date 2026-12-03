#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate llms-full.txt by concatenating curated documentation and core specs."""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SECTIONS = [
    "llms.txt",
    "README.md",
    "CLAIMS.md",
    "LIMITATIONS.md",
    "REPLICATION.md",
    "lean/STATEMENT_FIDELITY.md",
    "docs/architecture.md",
    "docs/verification.md",
    "docs/faq.md",
    "docs/glossary.md",
]


def main() -> int:
    chunks: list[str] = [
        "# pauli-doily-bridge — Complete LLM Context Bundle (`llms-full.txt`)\n",
        "Generated automatically by `scripts/generate_llms_full.py`.\n",
    ]
    for rel in SECTIONS:
        p = ROOT / rel
        if p.exists():
            chunks.append(f"\n---\n\n## FILE: `{rel}`\n\n")
            chunks.append(p.read_text(encoding="utf-8").strip() + "\n")
    out = ROOT / "llms-full.txt"
    out.write_text("".join(chunks), encoding="utf-8", newline="\n")
    print(f"Wrote {out.name} ({out.stat().st_size} bytes, {len(SECTIONS)} sections)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
