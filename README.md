# Six Birds Foundations II

Companion repository for the paper:

> **Six Birds Foundations II: Admissibility, Meta-Theory, and the Exact-Six Program**
> Ioannis Tsiokos. Preprint, Version 4, November 25, 2026.
> DOI (v4): [10.5281/zenodo.24530663](https://doi.org/10.5281/zenodo.24530663);
> v3 (October 2, 2026): [10.5281/zenodo.23096828](https://doi.org/10.5281/zenodo.23096828);
> v2 (Qeios, June 9, 2026): [10.32388/A6LBSO](https://doi.org/10.32388/A6LBSO);
> v1 (April 20, 2026): [10.5281/zenodo.19672278](https://doi.org/10.5281/zenodo.19672278)

This repository contains the LaTeX sources and submission artifacts for the
paper, together with a Lean 4 validation track. The authoritative Lean track is
the integrated full project under `lean/full/`. Version 4 adds the operational
package `lean/operational/` for the audited Markov instrument of Section 10. The
recovered Aristotle projects remain available as provenance and partial
supporting artifacts.

## Repository layout

```
paper/        LaTeX sources, bibliography, figures, tables, build outputs
lean/         Full Lean project, operational package, manifest, validator inputs,
              recovered artifacts
scripts/      Build and validation helpers
Makefile      Top-level paper build entry points
Aristotle/    Legacy root placeholder; not part of Lean validation
```

## Building the paper

Requires a TeX distribution providing `pdflatex`, `bibtex`, and a flattener
(`latexpand` or `texflatten`). With `latexmk` available the standard build is:

```bash
make paper-build
```

This produces:

- `paper/build/main.pdf` — the compiled paper.
- `paper/build/main_flat.tex` — a flattened single-file source.

To build the arXiv source bundle (`paper/build/arxiv_source_upload.zip`, with a
sha256 manifest in `paper/submission/arxiv_source_manifest.txt`) after
`make paper-build`:

```bash
python3 scripts/package_arxiv.py
```

To produce the Qeios single-file bundle (single `.tex`, single PDF, source
zip) under `paper/build/qeios_single/`:

```bash
make paper-qeios
```

To clean build outputs:

```bash
make paper-clean
make paper-qeios-clean
```

## Lean validation

The full integrated Lean project lives under [`lean/full/`](lean/full/). It
exports the `SixBirds` module family and backs all paper-label entries in
[`lean/manifest.toml`](lean/manifest.toml). The manifest covers the 16
definitions and 35 theorem/proposition claims it lists (the Version 3 results)
with full `definition` or `theorem` statuses.

Run the full strict validator with:

```bash
./scripts/validate_lean.sh --require-full
```

The explicit full-tier form is also supported:

```bash
./scripts/validate_lean.sh --tier full --require-full
```

For machine-readable output:

```bash
./scripts/validate_lean.sh --tier full --require-full --json /tmp/lean-validation.json
```

Strict validation distinguishes kernel-checked declaration coverage from the
semantically hardened full mechanization. In addition to builds, declaration
probes, declaration-kind checks, theorem axiom audits, and placeholder scans, it
rejects vacuous manifest-backed definitions such as public `:= True` stubs,
all-purpose classifiers, and trivial well-formedness predicates.

The JSON report includes per-entry build, declaration-probe, declaration-kind,
axiom-audit, placeholder-scan, and semantic-audit status, plus aggregate
semantic-audit totals. CI runs both the recovered partial track and the strict
full-mechanization track.

The operational package for Section 10 lives under
[`lean/operational/`](lean/operational/) (Lean 4, Mathlib `v4.28.0`). It
imports `SixBirds.Roles` and `SixBirds.FATCD` from `lean/full/` unchanged; its
README lists the changes from its source and the dependency audit. Build it
with:

```bash
cd lean/operational
lake build
lake env lean audit/DependencyAudit.lean
```

Appendix C of the paper lists which results each package covers and which are
proved on paper only.

The recovered partial track can still be checked directly:

```bash
./scripts/validate_lean.sh --tier recovered
```

## Citation

```bibtex
@misc{tsiokos2026sixbirds2,
  author = {Tsiokos, Ioannis},
  title  = {Six Birds Foundations II: Admissibility, Meta-Theory, and the Exact-Six Program},
  year   = {2026},
  doi    = {10.5281/zenodo.24530663},
  note   = {Preprint, Version 4}
}
```
