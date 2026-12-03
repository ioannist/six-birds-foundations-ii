# Operational package (Foundations II, Version 4, Section 10)

Lean 4 and Mathlib `v4.28.0` (Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`).
This package is separate from `../full`. It imports the v3 modules `SixBirds.Roles` and
`SixBirds.FATCD` unchanged, through the path dependency `../full`.

## Source

The package is ported from the Lean development of the 22 November 2026 precursor to *One Word Against Two* (commit `c34d5f4`
of the [`one-word-against-two`](https://github.com/ioannist/one-word-against-two) repository). That draft carried its own byte-identical copies of the two
v3 modules; here the modules are taken from `../full` instead.

## Changes from the source

Two files changed. Every other file in `MovingProjection/` is byte-identical to the source.

- **`ExactSix.lean`.** `finalCapabilitiesPhase` is no longer private. Its proof is unchanged:
  it uses the attained-cover classification only.
- **`Example.lean`.** The six adjacent connections of the coupled example are proved
  **without the signed-core criterion**. The source routed them through `exact_six_iff`.
  - `rewrite_factorable`: an explicit rational mesh of the response `α_c` at fixed rates,
    register and profile. Each marked entry changes by at most `|Δα_c|/8`; `marked_sub` and
    `mesh_near` prove this.
  - `gate_step`: the gate is a single cover. Reciprocity of any lawful register forces the two gated
    entries to vanish together (`reciprocal_mask`), so no attained profile lies strictly between
    the two endpoints.
  - The terminal, earlier, route and publication connections: `finalCapabilitiesPhase`
    at a fixed law and support.
  - `gated_to_zero` and `zero_to_rewritten` keep their statements, with the new proofs. The
    signed-core lemmas `damping_on_unheld_mark` and `signature_at_zero` are removed, since nothing else used them.

## Audits

Run `lake build`, then `lake env lean audit/DependencyAudit.lean`.

- **Build.** `lake build` completes with no errors and no warnings (2392 jobs).
- **Declaration dependencies.** `audit/DependencyAudit.lean` computes, for each declaration behind
  results C–E of the paper (the omission theorem, the obstruction, readback transport, the live-position
  lemma, the five-family theorem, the minimum, the terminal contract and the role realization), the set of
  every constant it transitively uses. It flags any constant of the signed-core criterion (result B).
  - Output: `audit/dependency_audit.txt`.
  - The B predicate matches the full criterion (`factorable_iff`, `exact_six_iff`, the signed core and its classification). It also matches, by qualified-name prefix, the standalone proof components:
    - the unsigned core and its lemmas (`Contraction`);
    - scaling and rational contraction (`Spectral`);
    - `contracts_of_limit`;
    - `logSegment`;
    - `fineConnected_same_chart`.
  - All 29 targets are **B-free**. They include D's generic sufficiency roots `uniform_and_split_same_elementary_edits`, `uniform_clock_chain_iff` and `uniformClock_card`.
  - Seven positive controls report `USES-B`, which confirms that the audit detects the dependence:
    - `table_exact_six`;
    - `exact_six_on_readouts`;
    - `signature_invariant_of_factorable`;
    - four declarations in `AuditControl` that call `rational_contraction`, `contracts_of_limit`, `fineConnected_same_chart` and `core_eq_iff_common_reduct` directly.
- **Axioms.** Every target uses only `propext`, `Quot.sound` and `Classical.choice`.

## What remains in the package

The package still contains the source's signed-core development (`Spectral`, `Contraction`,
`Classification`, `ExactSix.factorable_iff`, `Experiments.exact_six_iff`, `StagedContraction`).
Several shared modules import it, and the dependency audit shows that none of the 29 audited C–E targets uses it.
Section 10 cites the signed-core criterion from *One Word Against Two* (10.5281/zenodo.24494014,
`thm:directed`) and does not rely on this copy.

## Scope

Lean checks the concrete witness, audit and activation model. The manuscript translates that model into the v3 record
grammar and the prescribed certificate forms. That correspondence is a paper argument.
