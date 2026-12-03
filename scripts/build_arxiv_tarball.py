#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build deterministic-mtime dist/arxiv_submission.tar.gz and verify clean-room Tectonic build."""

from __future__ import annotations

import argparse
import gzip
import io
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
OUT_TGZ = ROOT / "dist" / "arxiv_submission.tar.gz"

FILES = (
    ("main.tex", PAPER / "main.tex"),
    ("main.bbl", PAPER / "main.bbl"),
    ("references.bib", PAPER / "references.bib"),
    ("figures/fig1_35cuts_parity.pdf", PAPER / "figures" / "fig1_35cuts_parity.pdf"),
    ("figures/fig2_moonlab_parity.pdf", PAPER / "figures" / "fig2_moonlab_parity.pdf"),
    ("figures/fig3_qgt_spectroscopy.pdf", PAPER / "figures" / "fig3_qgt_spectroscopy.pdf"),
    ("figures/fig4_verification_stack.pdf", PAPER / "figures" / "fig4_verification_stack.pdf"),
)


def find_tectonic() -> str | None:
    exe = shutil.which("tectonic")
    if exe:
        return exe
    local = Path.home() / ".local" / "bin" / ("tectonic.exe" if os.name == "nt" else "tectonic")
    return str(local) if local.exists() else None


def build_tarball() -> bytes:
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tf:
            for arcname, src in FILES:
                if not src.exists():
                    raise FileNotFoundError(f"Missing manuscript input: {src}")
                data = src.read_bytes()
                ti = tarfile.TarInfo(name=arcname)
                ti.size = len(data)
                ti.mtime = 0
                ti.mode = 0o644
                ti.uid = 0
                ti.gid = 0
                ti.uname = ""
                ti.gname = ""
                tf.addfile(ti, io.BytesIO(data))
    payload = buf.getvalue()
    OUT_TGZ.parent.mkdir(parents=True, exist_ok=True)
    OUT_TGZ.write_bytes(payload)
    return payload


def verify_cleanroom() -> None:
    tectonic = find_tectonic()
    if not tectonic:
        raise RuntimeError("tectonic executable not found")
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        with tarfile.open(OUT_TGZ, "r:gz") as tf:
            tf.extractall(tdp, filter="data")
        out_dir = tdp / "out"
        out_dir.mkdir()
        proc = subprocess.run(
            [tectonic, "-X", "compile", str(tdp / "main.tex"), "--outdir", str(out_dir), "--keep-logs"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            print(proc.stdout, proc.stderr, file=sys.stderr)
            raise RuntimeError(f"Clean-room compile failed with exit code {proc.returncode}")
        log_text = (out_dir / "main.log").read_text(errors="ignore")
        bad = [
            ln
            for ln in log_text.splitlines()
            if any(k in ln for k in ("Overfull", "Underfull", "Undefined", "Error"))
            and "infwarerr" not in ln
        ]
        if bad:
            raise RuntimeError(f"Clean-room warnings found: {bad[:5]}")
        pdf_size = (out_dir / "main.pdf").stat().st_size
        print(f"Clean-room arXiv compile PASS: 0 warnings, PDF {pdf_size} bytes")


def main() -> int:
    parser = argparse.ArgumentParser(description="Build & verify deterministic arXiv tarball.")
    parser.add_argument("--verify", action="store_true", help="Clean-room compile extracted tarball.")
    args = parser.parse_args()
    payload = build_tarball()
    print(f"Wrote deterministic {OUT_TGZ.relative_to(ROOT)} ({len(payload)} bytes)")
    if args.verify:
        verify_cleanroom()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
