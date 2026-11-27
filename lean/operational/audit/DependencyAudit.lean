import MovingProjection

/-! Declaration-dependency and axiom audit for the Foundations II v4 operational
package. For each C–E target, scan every transitively used constant, flag those that
belong to the signed-core criterion (result B), report up to eight flagged constants
per target, and list the axioms used. -/

open Lean Elab Command

private def hasSub (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- Standalone components of the signed-core proof: the unsigned core
(`Contraction`), scaling and rational contraction (`Spectral`), limit contraction and
chart paths. Shared law definitions, the inverse modulus and the cover-chain machinery
stay allowed. A constant is flagged if one of these names is a prefix of it. -/
private def bComponents : List Name :=
  [`MovingProjection.Damping, `MovingProjection.Contracts, `MovingProjection.Reduces,
   `MovingProjection.IsCore, `MovingProjection.exists_core, `MovingProjection.core,
   `MovingProjection.isCore_core, `MovingProjection.core_eq_of_reduces,
   `MovingProjection.core_eq_iff_common_reduct, `MovingProjection.MonomialTest.holds_scale,
   `MovingProjection.Legal.scale, `MovingProjection.support_scale_zero,
   `MovingProjection.rational_contraction, `MovingProjection.contracts_of_limit,
   `MovingProjection.logSegment, `MovingProjection.fineConnected_same_chart]

/-- Constants that constitute, or only make sense through, the signed-core criterion. -/
private def isB (n : Name) : Bool :=
  let s := n.toString
  bComponents.any (·.isPrefixOf n) ||
  ["signedCore", "SignedCore", "factorable_iff", "exact_six_iff", "exact_six_on_readouts",
   "table_exact_six", "signature_invariant_of_factorable", "finePhysical_of_signedCore",
   "Protocol.signature", "readoutSignature", "fineConnected_scale", "spectral_classification",
   "signedCore_classification"].any (hasSub s ·)

private def deps (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet do
        unless seen.contains m do stack := stack.push m
  return seen

private def targets : List String :=
  ["single_edit_requires_all_six", "adjacent_factorable", "omission_fails",
   "six_indispensable_on_one_source", "obstruction_at_native_tolerance",
   "obstructionTolerance_value", "no_factorization", "recorded_obstruction",
   "table_omitting_iff", "table_chain_iff", "elementary_iff_unique_effect",
   "same_tests_same_effect", "readoutOmitting_iff", "gate_step", "rewrite_factorable",
   "every_basis_two_grades", "minimum_complete_catalogue", "six_with_terminal_contract",
   "every_position_live", "complete_iff_live", "isBasis_iff",
   "all_roles_active", "role_realization", "one_recorded_edit_needs_all_six",
   "every_effect_occurs", "all_exact_witnesses",
   -- D's generic sufficiency roots
   "uniform_and_split_same_elementary_edits", "uniform_clock_chain_iff", "uniformClock_card",
   -- positive controls: these use the signed-core criterion and must report USES-B
   "table_exact_six", "exact_six_on_readouts", "signature_invariant_of_factorable",
   "controlContraction", "controlLimit", "controlChart", "controlCore"]

/-! Positive controls that call standalone signed-core components directly. -/
namespace MovingProjection.AuditControl
def controlContraction := @MovingProjection.rational_contraction
def controlLimit := @MovingProjection.contracts_of_limit
def controlChart := @MovingProjection.fineConnected_same_chart
def controlCore := @MovingProjection.core_eq_iff_common_reduct
end MovingProjection.AuditControl

elab "#dependency_audit" : command => do
  let env ← getEnv
  let mut found : Array Name := #[]
  for (n, _) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    if n.getRoot == `MovingProjection && !n.isInternal then
      if let .str _ last := n then
        if targets.contains last then found := found.push n
  let sorted := found.qsort (·.toString < ·.toString)
  for n in sorted do
    let ds := deps env n
    let bad := ds.toList.filter isB
    let axs ← liftCoreM (Lean.collectAxioms n)
    let verdict := if bad.isEmpty then "B-FREE" else "USES-B"
    logInfo m!"{verdict} {n}  deps={ds.size}  axioms={axs.toList}  B-hits={bad.take 8}"
  let missing := targets.filter fun t => !(sorted.any fun n => match n with
    | .str _ last => last == t | _ => false)
  logInfo m!"targets not found: {missing}"

#dependency_audit
