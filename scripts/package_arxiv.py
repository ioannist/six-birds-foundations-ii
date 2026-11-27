#!/usr/bin/env python3
"""Build the arXiv source bundle for Foundations II.

The bundle is the flattened source (paper/build/main_flat.tex, produced by
`make paper-build`) shipped as main.tex with \\pdfoutput=1 on its first line,
the BibTeX output main.bbl, and the one PDF figure that the source includes.
The staging tree is written file by file; nothing is deleted.

Outputs:
  paper/build/arxiv_source_staging/         staging tree
  paper/build/arxiv_source_upload.zip       upload bundle
  paper/build/<versioned name>_arxiv_source.zip  identical copy
  paper/submission/arxiv_source_manifest.txt     sizes and sha256
"""
import hashlib
import re
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper"
BUILD = PAPER / "build"
STAGE = BUILD / "arxiv_source_staging"
ZIP = BUILD / "arxiv_source_upload.zip"
NAMED = BUILD / "2026_Tsiokos_Six_Birds_Foundations_II_v4_arxiv_source.zip"
MANIFEST = PAPER / "submission" / "arxiv_source_manifest.txt"


def fail(msg: str) -> None:
    print(f"[package_arxiv] ERROR: {msg}", file=sys.stderr)
    sys.exit(2)


flat = BUILD / "main_flat.tex"
bbl = BUILD / "main.bbl"
for p in (flat, bbl):
    if not p.is_file():
        fail(f"{p} missing; run `make paper-build` first")
if flat.stat().st_mtime < (PAPER / "main.tex").stat().st_mtime:
    fail("main_flat.tex is older than main.tex; rebuild")

src = flat.read_text(encoding="utf-8")
if re.search(r"\\(input|include)\{", src):
    fail("flattened source still contains \\input or \\include")
if re.search(r"^\s*%", src, re.M):
    fail("flattened source contains comment lines; review before shipping")
graphics = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", src)

files = {"main.tex": ("\\pdfoutput=1\n" + src).encode("utf-8"),
         "main.bbl": bbl.read_bytes()}
for g in graphics:
    gp = PAPER / g
    if gp.suffix.lower() == ".eps" or not gp.is_file():
        fail(f"figure {g} missing or EPS")
    files[g] = gp.read_bytes()

for name, data in sorted(files.items()):
    out = STAGE / name
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(data)
stale = sorted(str(p.relative_to(STAGE)) for p in STAGE.rglob("*")
               if p.is_file() and str(p.relative_to(STAGE)) not in files)
if stale:
    fail(f"staging tree has files outside the bundle: {stale}; remove them by hand")

for target in (ZIP, NAMED):
    with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data in sorted(files.items()):
            z.writestr(name, data)

lines = [f"{n} | {len(d)} bytes | sha256={hashlib.sha256(d).hexdigest()}"
         for n, d in sorted(files.items())]
zb = ZIP.read_bytes()
lines.append(f"# zip {ZIP.relative_to(ROOT)} | {len(zb)} bytes | "
             f"sha256={hashlib.sha256(zb).hexdigest()}")
MANIFEST.write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"[package_arxiv] Wrote {ZIP} and {NAMED.name}")
print("\n".join(lines))
