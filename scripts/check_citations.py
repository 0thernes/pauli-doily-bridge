#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Validate paper/references.bib syntax, citation completeness against paper/main.tex,
and (with --live) verify every DOI and arXiv identifier against Crossref & arXiv APIs
including Crossref retraction/update metadata."""

from __future__ import annotations

import argparse
import json
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
BIB_PATH = ROOT / "paper" / "references.bib"
TEX_PATH = ROOT / "paper" / "main.tex"
OUT_PATH = ROOT / "results" / "citations_verified.json"


def parse_bib(text: str) -> dict[str, dict[str, str]]:
    entries: dict[str, dict[str, str]] = {}
    for m in re.finditer(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", text):
        kind, key = m.group(1).lower(), m.group(2)
        start = m.end()
        depth = 1
        i = start
        while i < len(text) and depth > 0:
            if text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth -= 1
            i += 1
        body = text[start : i - 1]
        fields: dict[str, str] = {"_type": kind}
        for fm in re.finditer(r"(\w+)\s*=\s*\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}", body):
            fields[fm.group(1).lower()] = " ".join(fm.group(2).split())
        entries[key] = fields
    return entries


def cited_keys(tex: str) -> set[str]:
    keys: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in m.group(1).split(","):
            ks = k.strip()
            if ks:
                keys.add(ks)
    return keys


def fetch_json(url: str) -> dict[str, object]:
    req = Request(url, headers={"User-Agent": "pauli-doily-bridge/1.1.0 (mailto:0_0@0thernes.art)"})
    with urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))  # type: ignore[no-any-return]


def live_verify(entries: dict[str, dict[str, str]]) -> dict[str, object]:
    report: dict[str, object] = {"total_entries": len(entries), "entries": {}}
    results: dict[str, dict[str, object]] = {}
    for key, fields in sorted(entries.items()):
        doi = fields.get("doi", "").strip()
        url = fields.get("url", "").strip()
        eprint = fields.get("eprint", "").strip()
        if not eprint and "arxiv.org/abs/" in url:
            eprint = url.split("arxiv.org/abs/", 1)[1].strip("/")

        rec: dict[str, object] = {"type": fields.get("_type", ""), "title_bib": fields.get("title", "")}
        if doi:
            data = fetch_json(f"https://api.crossref.org/works/{doi}")
            msg = data["message"]
            assert isinstance(msg, dict)
            updates = msg.get("update-to", []) or []
            retracted = any("retract" in str(u.get("type", "")).lower() for u in updates if isinstance(u, dict))
            if retracted:
                raise RuntimeError(f"Retracted DOI detected for {key}: {doi}")
            titles = msg.get("title") or [""]
            title_api = titles[0] if isinstance(titles, list) and titles else ""
            rec.update({
                "source": "crossref",
                "doi": doi,
                "status": "OK",
                "retracted": False,
                "title_api": title_api,
            })
            print(f"[OK][Crossref] {key:22s} {doi}")
        elif eprint:
            req = Request(
                f"https://export.arxiv.org/api/query?id_list={eprint}",
                headers={"User-Agent": "pauli-doily-bridge/1.1.0"},
            )
            with urlopen(req, timeout=25) as resp:
                xml_data = resp.read().decode("utf-8")
            ns = {"a": "http://www.w3.org/2005/Atom"}
            root = ET.fromstring(xml_data)
            entry = root.find("a:entry", ns)
            if entry is None:
                raise RuntimeError(f"arXiv entry missing for {key}: {eprint}")
            title = " ".join((entry.findtext("a:title", "", ns) or "").split())
            if not title or title == "Error":
                raise RuntimeError(f"arXiv lookup failed for {key}: {eprint}")
            rec.update({
                "source": "arxiv",
                "eprint": eprint,
                "status": "OK",
                "retracted": False,
                "title_api": title,
            })
            print(f"[OK][arXiv]    {key:22s} {eprint}")
        else:
            raise RuntimeError(f"Entry {key} lacks both DOI and arXiv identifier")
        results[key] = rec
    report["entries"] = results
    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper/references.bib and citations.")
    parser.add_argument("--live", action="store_true", help="Also query Crossref & arXiv APIs live.")
    args = parser.parse_args()

    bib_text = BIB_PATH.read_text(encoding="utf-8", newline="\n")
    tex_text = TEX_PATH.read_text(encoding="utf-8", newline="\n")
    entries = parse_bib(bib_text)
    cited = cited_keys(tex_text)

    if not entries:
        print("ERROR: No BibTeX entries parsed.", file=sys.stderr)
        return 1

    missing = sorted(cited - set(entries.keys()))
    unused = sorted(set(entries.keys()) - cited)
    if missing:
        print(f"ERROR: Cited keys missing from references.bib: {missing}", file=sys.stderr)
        return 1
    if unused:
        print(f"ERROR: Uncited keys in references.bib: {unused}", file=sys.stderr)
        return 1

    for key, fields in sorted(entries.items()):
        for req_field in ("author", "title", "year"):
            if not fields.get(req_field):
                print(f"ERROR: Entry {key} missing required field '{req_field}'", file=sys.stderr)
                return 1
        if not (fields.get("doi") or fields.get("eprint") or "arxiv.org/abs/" in fields.get("url", "")):
            print(f"ERROR: Entry {key} missing verifiable DOI or arXiv identifier", file=sys.stderr)
            return 1

    print(f"BibTeX syntax & completeness PASS: {len(entries)}/{len(entries)} cited entries valid.")
    if args.live:
        live_verify(entries)
        print(f"Live Crossref/arXiv/retraction audit PASS: {len(entries)}/{len(entries)} verified -> {OUT_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
