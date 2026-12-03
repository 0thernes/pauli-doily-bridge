# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live-verify all DOIs and arXiv identifiers cited in paper/references.bib against Crossref & arXiv APIs."""

from __future__ import annotations

import json
from pathlib import Path
import sys
from urllib.request import Request, urlopen

DOIS = [
    "10.1016/0375-9601(90)90172-K",      # Peres 1990
    "10.1103/PhysRevLett.65.3373",       # Mermin 1990
    "10.1103/RevModPhys.65.803",         # Mermin 1993
    "10.1088/1751-8113/41/37/375303",    # Saniga & Planat 2008 / Havlicek-Odehnal-Saniga check
    "10.22331/q-2025-01-20-1601",        # Muller, Saniga, Giorgetti, de Boutray, Holweck 2025 (Quantum)
    "10.1063/1.5141458",                 # Verteletskyi, Yen, Izmaylov 2020 (JCP)
    "10.1103/PhysRevE.76.022101",        # You, Li, Gu 2007 (PRE)
    "10.1038/s41567-021-01269-1",        # Laurell / Scheie QFI neutron check
    "10.1103/PhysRevB.103.224434",       # Scheie et al. 2021 (PRB)
    "10.1103/PhysRevA.70.052328",        # Aaronson & Gottesman 2004 (PRA)
    "10.1016/0375-9601(90)90790-U",      # Check alternative / backup
]

ARXIVS = [
    "2206.03599",  # Muller, Saniga, Giorgetti, de Boutray, Holweck
    "2409.15249",  # Scheie et al. Entanglement Witnesses Tutorial / QFI
    "1907.03358",  # Verteletskyi, Yen, Izmaylov
]


def fetch_json(url: str) -> dict:
    req = Request(url, headers={"User-Agent": "pauli-doily-bridge/1.0 (mailto:0_0@0thernes.art)"})
    with urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def main() -> None:
    out = {"dois": {}, "arxiv": {}}
    for doi in DOIS:
        try:
            d = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
            authors = [f"{a.get('family', '')}, {a.get('given', '')}" for a in d.get("author", [])[:6]]
            year = (d.get("published", {}).get("date-parts", [[None]])[0][0]
                    or d.get("issued", {}).get("date-parts", [[None]])[0][0])
            out["dois"][doi] = {
                "status": "OK",
                "title": (d.get("title") or [""])[0],
                "authors": authors,
                "journal": (d.get("container-title") or [""])[0],
                "volume": d.get("volume", ""),
                "page": d.get("page", ""),
                "year": year,
            }
            print(f"[OK] {doi} -> {authors[0] if authors else '?'} ({year}): {out['dois'][doi]['title'][:65]}")
        except Exception as exc:
            out["dois"][doi] = {"status": f"ERR: {exc}"}
            print(f"[ERR] {doi}: {exc}")

    for aid in ARXIVS:
        try:
            req = Request(
                f"https://export.arxiv.org/api/query?id_list={aid}",
                headers={"User-Agent": "pauli-doily-bridge/1.0"},
            )
            with urlopen(req, timeout=20) as resp:
                xml = resp.read().decode("utf-8")
            import xml.etree.ElementTree as ET
            ns = {"a": "http://www.w3.org/2005/Atom"}
            root = ET.fromstring(xml)
            entry = root.find("a:entry", ns)
            title = " ".join(entry.findtext("a:title", "", ns).split())
            authors = [a.findtext("a:name", "", ns) for a in entry.findall("a:author", ns)]
            pub = entry.findtext("a:published", "", ns)[:4]
            out["arxiv"][aid] = {"status": "OK", "title": title, "authors": authors, "year": pub}
            print(f"[OK] arXiv:{aid} -> {authors[0] if authors else '?'} ({pub}): {title[:65]}")
        except Exception as exc:
            out["arxiv"][aid] = {"status": f"ERR: {exc}"}
            print(f"[ERR] arXiv:{aid}: {exc}")

    out_path = Path(__file__).resolve().parents[1] / "results" / "citations_verified.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
