import MovingProjection.Experiments
import MovingProjection.Omission
import MovingProjection.Obstruction

/-! A coupled parity/register source on which all six effect tests are strict. -/

namespace MovingProjection.Example

open scoped BigOperators

abbrev Mark := Fin 4
abbrev Cell := Fin 4
abbrev Profile := Capabilities Mark Bool Cell Bool Bool 1

def parity : ParityBasis Unit Bool where
  value := fun _ x => if x then -1 else 1
  abs_eq_one := by intro _ x; cases x <;> norm_num
  balance := by intro i; simp
  orthogonal := by intro i j; cases i; cases j; norm_num [Fintype.sum_bool]

def testPair : Bool → TimedPair Mark 2
  | false => ⟨0,1,[0],[1],rfl,by decide⟩
  | true => ⟨2,3,[0],[0],rfl,by decide⟩

def check : Bool → AuditQuery Mark Unit 2
  | false => .calibration 1 () (1/4)
  | true => .calibration 2 () (1/8)

def experiment : NativeExperiments Mark Unit Bool Cell Bool Bool where
  parity := parity
  weights := fun _ => 1/4
  weights_pos := by intro _; norm_num
  weights_unit := by norm_num [Fin.sum_univ_succ]
  reversal := id
  reversal_involutive := fun _ => rfl
  δ := 1/8
  κ := 1/2
  δ_pos := by norm_num
  κ_lt_one := by norm_num
  horizon := 2
  license := testPair
  audit := check
  policy := fun _ => True

noncomputable abbrev D := experiment.protocol

abbrev State := D.State 1

def bit : Setoid Cell := Setoid.ker fun u : Cell => decide (u.val < 2)

def localGate (u v : Cell) : ℚ :=
  if u.val < 2 ∧ v.val < 2 then if u = v then 1/2 else 0 else 1/4

def table (gated : Bool) : Register Mark Bool Cell :=
  fun m x y u v =>
    if gated = true ∧ m = 2 ∧ x = false ∧ y = false then localGate u v else 1/4

private theorem table_nonneg (g : Bool) (m : Mark) (x y : Bool) (u v : Cell) :
    0 ≤ table g m x y u v := by
  unfold table
  split
  · unfold localGate
    split
    · split <;> norm_num
    · norm_num
  · norm_num

private theorem gate_rows (u : Cell) : ∑ v, localGate u v = 1 := by
  fin_cases u <;> norm_num [localGate, Fin.sum_univ_succ]

private theorem table_rows (g : Bool) (m : Mark) (x y : Bool) (u : Cell) :
    ∑ v, table g m x y u v = 1 := by
  by_cases h : g = true ∧ m = 2 ∧ x = false ∧ y = false
  · simp only [table, if_pos h, gate_rows]
  · norm_num [table, if_neg h, Fin.sum_univ_succ]

private theorem table_symmetric (g : Bool) (m : Mark) (x y : Bool) (u v : Cell) :
    table g m x y u v = table g m y x v u := by
  have h : (g = true ∧ m = 2 ∧ x = false ∧ y = false) ↔
      (g = true ∧ m = 2 ∧ y = false ∧ x = false) := by tauto
  simp only [table, h]
  by_cases hh : g = true ∧ m = 2 ∧ y = false ∧ x = false
  · simp only [localGate, and_comm, eq_comm]
  · simp [hh]

private theorem gate_blocks (u : Cell) (f : Cell → Bool)
    (h01 : f 0 = f 1) :
    (∑ v, if f v then localGate u v else 0) = ∑ v, if f v then (1/4 : ℚ) else 0 := by
  by_cases hf : f 0 = true <;>
    fin_cases u <;> norm_num [Fin.sum_univ_succ, localGate, ← h01, hf] <;> ring

private theorem valid_bit_table (g : Bool) :
    RegisterValid (fun _ : Cell => 1/4) (id : Mark → Mark) bit (table g) := by
  refine ⟨table_nonneg g, table_rows g, ?_, ?_, ?_⟩
  · intro m x y v
    simp_rw [table_symmetric g m x y]
    rw [← Finset.mul_sum, table_rows, mul_one]
  · intro m x y u v
    rw [table_symmetric g m x y u v]
    rfl
  · intro m x y u f hf
    have h01 : f 0 = f 1 := hf 0 1 (by rfl)
    by_cases h : g = true ∧ m = 2 ∧ x = false ∧ y = false
    · simp only [table, if_pos h]
      exact gate_blocks u f h01
    · simp only [table, if_neg h]

def packing (showBit : Bool) : Setoid Cell := if showBit then bit else ⊤

def grades (early terminal : Bool) (t : Fin 2) : (Setoid Cell)ᵒᵈ :=
  OrderDual.toDual (packing (if t = 0 then early else terminal))

def capabilities (gated earlier terminal licensed published : Bool) : Profile where
  mask := OrderDual.toDual (registerMask (table gated))
  grades := grades earlier terminal
  licenses := if licensed then {false,true} else {false}
  published := if published then {false,true} else {false}

def spectrum (a c : ℚ) (m : Mark × Unit) : ℚ :=
  match m.1.val with
  | 0 => a
  | 1 => 1/4
  | 2 => c
  | _ => 1/8

def law (g : Bool) (a c : ℚ) : PhysicalLaw Mark Unit Bool Cell :=
  ⟨fun _ => 1/4, spectrum a c, table g⟩

private theorem nested_grades {e t : Bool} (h : e = true → t = true) :
    Monotone (grades e t) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · cases e
    · change packing t ≤ (⊤ : Setoid Cell)
      exact le_top
    · have ht := h rfl
      subst t
      exact le_rfl
  · exact (show ¬ ((1 : Fin 2) ≤ 0) by decide) hij |>.elim
  · exact le_rfl

private theorem legal_example (g e t l p : Bool) (a c : ℚ)
    (hnested : e = true → t = true) (ha : a*a = (1/4 : ℚ)^2)
    (haBound : |a| ≤ 1/2) (hcBound : |c| ≤ 1/2)
    (hc : l = true ∨ p = true → c = 1/8) :
    D.legal (capabilities g e t l p) (law g a c) := by
  refine ⟨nested_grades hnested, True.intro, ⟨?_, ?_, ?_, rfl⟩⟩
  · refine ⟨fun _ => by norm_num [D, NativeExperiments.protocol, experiment, law], ?_, ?_⟩
    · norm_num [law, Fin.sum_univ_succ]
    · intro r hr
      change r ∈ D.checks.rateTests (capabilities g e t l p).licenses
        (capabilities g e t l p).published at hr
      simp only [ProbeCatalog.rateTests, List.mem_append, List.mem_flatMap] at hr
      rcases hr with ⟨b, _, hb⟩ | ⟨b, _, hb⟩
      · cases b <;> change r ∈ [⟨_,1⟩] at hb <;> obtain rfl := List.mem_singleton.mp hb <;>
          apply (route_rate_compile _ _ _ 1).2 <;>
          norm_num [experiment, testPair, TimedPair.left, TimedPair.right, law] <;> rfl
      · cases b <;> cases hb
  · refine ⟨?_, ?_⟩
    · intro r hr
      change r ∈ D.checks.spectralTests (capabilities g e t l p).licenses
        (capabilities g e t l p).published at hr
      simp only [ProbeCatalog.spectralTests,List.mem_append,List.mem_flatMap,Finset.mem_toList] at hr
      rcases hr with (hh | ⟨b,hb,hs⟩) | ⟨b,hb,hs⟩
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hh
        cases q
        simp [MonomialTest.holds, reversalTest, experiment]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
        cases i
        cases b
        · change (routeCharacterTest [0,0] [1,1] ()).holds (fun mi => spectrum a c mi)
          let f (m : Mark) (i : Unit) := spectrum a c (m,i)
          change monomial (characterExponent [0,0] ()) (fun mi => f mi.1 mi.2) =
            1 * monomial (characterExponent [1,1] ()) (fun mi => f mi.1 mi.2)
          rw [character_monomial [0,0] () f, character_monomial [1,1] () f, one_mul]
          simpa [f, spectrum, pow_two] using ha
        · have hp : l = true := by cases l <;> simp_all [capabilities]
          change (routeCharacterTest [2,0] [3,0] ()).holds (fun mi => spectrum a c mi)
          let f (m : Mark) (i : Unit) := spectrum a c (m,i)
          change monomial (characterExponent [2,0] ()) (fun mi => f mi.1 mi.2) =
            1 * monomial (characterExponent [3,0] ()) (fun mi => f mi.1 mi.2)
          rw [character_monomial [2,0] () f, character_monomial [3,0] () f, one_mul]
          norm_num [f, spectrum, hc (Or.inl hp)]
      · cases b
        · change r ∈ [calibrationTest (1 : Mark) () (1/4)] at hs
          obtain rfl := List.mem_singleton.mp hs
          norm_num [MonomialTest.holds, calibrationTest, pointMonomial, spectrum, law, monomial,
            pointExponent, Fin.sum_univ_succ, Fintype.prod_prod_type]
        · have hp : p = true := by cases p <;> simp_all [capabilities]
          change r ∈ [calibrationTest (2 : Mark) () (1/8)] at hs
          obtain rfl := List.mem_singleton.mp hs
          have H : monomial (pointExponent ((2 : Mark), ())) (law g a c).spectrum =
              1/8 := by rw [pointMonomial]; norm_num [law, spectrum, hc (Or.inr hp)]
          simpa [MonomialTest.holds, calibrationTest, monomial] using H
    · intro b hb
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hb
      change (∑ i : Unit, |spectrum a c (m,i)|) ≤ 1/2
      simp only [Fintype.sum_unique]
      fin_cases m <;> norm_num [spectrum] <;> assumption
  · apply (valid_bit_table g).coarsen
    cases t
    · exact le_top
    · exact le_rfl

noncomputable def initial : State :=
  ⟨capabilities false false false false false, law false (1/4) (-1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

noncomputable def gated : State :=
  ⟨capabilities true false false false false, law true (1/4) (-1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

noncomputable def throughZero : State :=
  ⟨capabilities true false false false false, law true (1/4) 0,
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

noncomputable def rewritten : State :=
  ⟨capabilities true false false false false, law true (1/4) (1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

noncomputable def packaged : State :=
  ⟨capabilities true false true false false, law true (1/4) (1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

noncomputable def disclosed : State :=
  ⟨capabilities true true true false false, law true (1/4) (1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

noncomputable def licensed : State :=
  ⟨capabilities true true true true false, law true (1/4) (1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl)⟩

noncomputable def published : State :=
  ⟨capabilities true true true true true, law true (1/4) (1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl)⟩

noncomputable def opposite : State :=
  ⟨capabilities false false false false false, law false (-1/4) (-1/8),
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

private theorem table_mask_mono {g g' : Bool} (h : g ≤ g') :
    registerMask (table g') ⊆ registerMask (table g) := by
  cases g
  · intro u _
    rcases u with ⟨m,x,y,s,t⟩
    change (0 : ℚ) < table false m x y s t
    norm_num [table]
  · have hg : g' = true := by
      cases g'
      · exact ((by decide : ¬ (true ≤ false)) h).elim
      · rfl
    subst g'
    exact fun _ hh => hh

private theorem packing_mono {a b : Bool} (h : a ≤ b) : packing b ≤ packing a := by
  cases a
  · exact le_top
  · have hb : b = true := by
      cases b
      · exact ((by decide : ¬ (true ≤ false)) h).elim
      · rfl
    subst b
    exact le_rfl

private theorem names_mono {a b : Bool} (h : a ≤ b) :
    (if a then ({false,true} : Finset Bool) else {false}) ⊆
      (if b then {false,true} else {false}) := by
  cases a <;> cases b <;> try simp
  exact ((by decide : ¬ (true ≤ false)) h).elim

private theorem capabilities_mono
    {g g' e e' t t' l l' p p' : Bool}
    (hg : g ≤ g') (he : e ≤ e') (ht : t ≤ t') (hl : l ≤ l') (hp : p ≤ p') :
    capabilities g e t l p ≤ capabilities g' e' t' l' p' := by
  refine Capabilities.le_coordinates.mpr ⟨table_mask_mono hg, ?_, names_mono hl, names_mono hp⟩
  intro i
  fin_cases i
  · exact packing_mono he
  · exact packing_mono ht

/-! ### Direct connections (Foundations II v4)

The adjacent connections below avoid the signed-core criterion. The rewrite is an
explicit rational mesh of the response `α_c` at fixed rates, register and profile;
the gate is a single cover, by reciprocity of the register; the other four
connections are capability covers at a fixed law. -/

/-- A state on the gated profile with response `c` at mark `c`. -/
noncomputable def meshState (c : ℚ) (hc : |c| ≤ 1/8) : State :=
  ⟨capabilities true false false false false, law true (1/4) c,
    legal_example _ _ _ _ _ _ _ (by decide) (by norm_num) (by norm_num)
      (hc.trans (by norm_num)) (fun h => by cases h <;> contradiction)⟩

private theorem table_true_nonneg (m : Mark) (x y : Bool) (u v : Cell) :
    0 ≤ table true m x y u v := by
  unfold table localGate; split_ifs <;> norm_num

private theorem table_true_le_one (m : Mark) (x y : Bool) (u v : Cell) :
    table true m x y u v ≤ 1 := by
  unfold table localGate; split_ifs <;> norm_num

private theorem spectrum_sub_le (a c c' : ℚ) (m : Mark) :
    |spectrum a c (m,()) - spectrum a c' (m,())| ≤ |c - c'| := by
  fin_cases m <;> simp [spectrum]

private theorem parity_abs (x : Bool) : |parity.value () x| = 1 := parity.abs_eq_one () x

/-- Only `α_c` varies, and each marked entry changes by at most `|Δα_c|/8`. -/
private theorem marked_sub (c c' : ℚ) (m : Mark) (s t : Bool × Cell) :
    (law true (1/4) c).marked D.kernel m s t - (law true (1/4) c').marked D.kernel m s t =
      (spectrum (1/4) c (m,()) - spectrum (1/4) c' (m,())) *
        (parity.value () s.1 * parity.value () t.1) * table true m s.1 t.1 s.2 t.2 / 8 := by
  simp only [PhysicalLaw.marked, nativeMarked, ParityBasis.kernel, law, Fintype.sum_unique,
    Fintype.card_bool]
  change (1/4 : ℚ) * ((1 + spectrum (1/4) c (m,()) * parity.value () s.1 * parity.value () t.1) / 2) *
      table true m s.1 t.1 s.2 t.2 -
    1/4 * ((1 + spectrum (1/4) c' (m,()) * parity.value () s.1 * parity.value () t.1) / 2) *
      table true m s.1 t.1 s.2 t.2 = _
  ring

private theorem mesh_near {c c' ε : ℚ} (h : |c - c'| < 8*ε) :
    PhysicalNear D.kernel ε (law true (1/4) c) (law true (1/4) c') := by
  intro m s t
  rw [marked_sub, abs_div, abs_mul, abs_mul, abs_mul, parity_abs, parity_abs,
    abs_of_nonneg (table_true_nonneg _ _ _ _ _)]
  have h1 := spectrum_sub_le (1/4) c c' m
  have h2 := table_true_le_one m s.1 t.1 s.2 t.2
  have h3 := table_true_nonneg m s.1 t.1 s.2 t.2
  have h4 := abs_nonneg (spectrum (1/4) c (m,()) - spectrum (1/4) c' (m,()))
  rw [show |(8:ℚ)| = 8 by norm_num, div_lt_iff₀ (by norm_num : (0:ℚ) < 8)]
  nlinarith

private theorem mesh_bound {c₀ c₁ t : ℚ} (h₀ : |c₀| ≤ 1/8) (h₁ : |c₁| ≤ 1/8)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : |c₀ + t * (c₁ - c₀)| ≤ 1/8 := by
  obtain ⟨a₀, b₀⟩ := abs_le.mp h₀
  obtain ⟨a₁, b₁⟩ := abs_le.mp h₁
  have p₁ : 0 ≤ (1 - t) * (c₀ + 1/8) := mul_nonneg (by linarith) (by linarith)
  have p₂ : 0 ≤ t * (c₁ + 1/8) := mul_nonneg ht₀ (by linarith)
  have p₃ : 0 ≤ (1 - t) * (1/8 - c₀) := mul_nonneg (by linarith) (by linarith)
  have p₄ : 0 ≤ t * (1/8 - c₁) := mul_nonneg ht₀ (by linarith)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The fixed-profile rewrite of `α_c` is factorable, by an explicit rational mesh. -/
theorem rewrite_factorable {c₀ c₁ : ℚ} (h₀ : |c₀| ≤ 1/8) (h₁ : |c₁| ≤ 1/8) :
    D.Factorable (meshState c₀ h₀) (meshState c₁ h₁) := by
  intro ε hε
  let N : ℕ := ⌈1 / (32 * ε)⌉₊ + 1
  have hN : (0 : ℚ) < N := by positivity
  have hNε : 1 < 32 * ε * N := by
    have hc : 1 / (32 * ε) ≤ (⌈1 / (32 * ε)⌉₊ : ℚ) := Nat.le_ceil _
    have : (N : ℚ) = ⌈1 / (32 * ε)⌉₊ + 1 := by push_cast [N]; ring
    rw [this]
    have h32 : 0 < 32 * ε := by positivity
    rw [div_le_iff₀ h32] at hc
    nlinarith
  let pt (k : ℕ) : ℚ := c₀ + ((k : ℚ) / N) * (c₁ - c₀)
  have hpt (k : ℕ) (hk : k ≤ N) : |pt k| ≤ 1/8 :=
    mesh_bound h₀ h₁ (by positivity)
      ((div_le_one hN).mpr (by exact_mod_cast hk))
  have hdiff : |c₁ - c₀| ≤ 1/4 := by
    calc |c₁ - c₀| ≤ |c₁| + |c₀| := abs_sub _ _
      _ ≤ 1/4 := by linarith
  have chain : ∀ k (hk : k ≤ N), D.Chain ε (meshState c₀ h₀) (meshState (pt k) (hpt k hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : meshState c₀ h₀ = meshState (pt 0) (hpt 0 hk) :=
        Protocol.State.ext rfl (by simp [meshState, pt])
      rw [← this]
    | succ k ih =>
      intro hk
      refine (ih (Nat.le_of_succ_le hk)).tail ⟨.rewrite, ?_⟩
      simp only [Protocol.Step, if_pos]
      refine ⟨rfl, mesh_near ?_⟩
      have : pt k - pt (k+1) = -((c₁ - c₀) / N) := by
        simp only [pt]; push_cast; field_simp; ring
      rw [this, abs_neg, abs_div, abs_of_pos hN, div_lt_iff₀ hN]
      nlinarith
  have hend : meshState (pt N) (hpt N le_rfl) = meshState c₁ h₁ :=
    Protocol.State.ext rfl (by simp [meshState, pt])
  exact hend ▸ chain N le_rfl

private def e₁ : Proposal Mark Bool Cell := (2,false,false,0,1)
private def e₂ : Proposal Mark Bool Cell := (2,false,false,1,0)

private theorem full_mask : registerMask (table false) = Set.univ := by
  ext e; simp [registerMask, table]

private theorem e₁_gated : e₁ ∉ registerMask (table true) := by
  simp [registerMask, table, localGate, e₁]

private theorem e₂_gated : e₂ ∉ registerMask (table true) := by
  simp [registerMask, table, localGate, e₂]

private theorem gated_compl (e : Proposal Mark Bool Cell)
    (he : e ∉ registerMask (table true)) : e = e₁ ∨ e = e₂ := by
  obtain ⟨m,x,y,u,v⟩ := e
  simp only [registerMask, Set.mem_setOf_eq, table, localGate] at he
  fin_cases m <;> cases x <;> cases y <;> fin_cases u <;> fin_cases v <;>
    simp_all [e₁, e₂]

/-- Reciprocity of a lawful register forces the two gated entries to vanish together. -/
private theorem reciprocal_mask {r : Profile} {a : PhysicalLaw Mark Unit Bool Cell}
    (h : D.legal r a) : e₁ ∈ r.mask.ofDual ↔ e₂ ∈ r.mask.ofDual := by
  rw [← Protocol.legal_mask h]
  have hrec := h.2.2.2.2.1.2.2.2.1 2 false false 0 1
  change (1/4 : ℚ) * a.register 2 false false 0 1 = 1/4 * a.register 2 false false 1 0 at hrec
  simp only [registerMask, Set.mem_setOf_eq, e₁, e₂]
  constructor <;> intro hh <;> linarith

private theorem mask_ne : (capabilities false false false false false).mask ≠
    (capabilities true false false false false).mask := by
  intro h
  have h' : registerMask (table false) = registerMask (table true) := congrArg OrderDual.ofDual h
  rw [full_mask] at h'
  exact e₁_gated (h' ▸ Set.mem_univ e₁)

/-- The gate is a single cover. -/
theorem gate_step (ε : ℚ) : D.Step ε .gate initial gated := by
  unfold Protocol.Step
  rw [if_neg (by decide), if_pos rfl]
  have hle : initial.profile ≤ gated.profile := capabilities_mono (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hlt : initial.profile < gated.profile :=
    lt_of_le_of_ne hle (fun h => mask_ne (congrArg Capabilities.mask h))
  refine ⟨⟨hlt, ?_⟩, ⟨mask_ne, rfl, rfl, rfl⟩, rfl, rfl⟩
  rintro r ⟨a, ha⟩ hpr hrq
  obtain ⟨hm₁, hg₁, hl₁, hp₁⟩ := Capabilities.le_coordinates.mp hpr.le
  obtain ⟨hm₂, hg₂, hl₂, hp₂⟩ := Capabilities.le_coordinates.mp hrq.le
  have hg : r.grades = (capabilities false false false false false).grades :=
    funext fun i => OrderDual.ofDual.injective (le_antisymm (hg₁ i) (hg₂ i))
  have hl : r.licenses = (capabilities false false false false false).licenses :=
    Finset.Subset.antisymm hl₂ hl₁
  have hp : r.published = (capabilities false false false false false).published :=
    Finset.Subset.antisymm hp₂ hp₁
  by_cases h₁ : e₁ ∈ r.mask.ofDual
  · have h₂ := (reciprocal_mask ha).mp h₁
    have hfull : r.mask.ofDual = registerMask (table false) := by
      rw [full_mask]
      apply Set.eq_univ_of_forall
      intro e
      by_cases he : e ∈ registerMask (table true)
      · exact hm₂ he
      · rcases gated_compl e he with rfl | rfl
        · exact h₁
        · exact h₂
    exact hpr.ne' (Capabilities.ext (congrArg OrderDual.toDual hfull) hg hl hp)
  · have h₂ : e₂ ∉ r.mask.ofDual := fun h => h₁ ((reciprocal_mask ha).mpr h)
    have hgate : r.mask.ofDual = registerMask (table true) := by
      apply Set.Subset.antisymm _ hm₂
      intro e he
      by_contra hne
      rcases gated_compl e hne with rfl | rfl
      · exact h₁ he
      · exact h₂ he
    exact hrq.ne (Capabilities.ext (congrArg OrderDual.toDual hgate) hg hl hp)

private theorem gated_eq : gated = meshState (-1/8) (by norm_num [abs_le]) :=
  Protocol.State.ext rfl rfl

private theorem throughZero_eq : throughZero = meshState 0 (by norm_num) :=
  Protocol.State.ext rfl rfl

private theorem rewritten_eq : rewritten = meshState (1/8) (by norm_num [abs_le]) :=
  Protocol.State.ext rfl rfl

theorem gated_to_zero : D.Factorable gated throughZero := by
  rw [gated_eq, throughZero_eq]; exact rewrite_factorable _ _

theorem zero_to_rewritten : D.Factorable throughZero rewritten := by
  rw [throughZero_eq, rewritten_eq]; exact rewrite_factorable _ _

theorem projected_law_changes :
    experiment.parity.kernel (fun i => gated.law.spectrum (2,i)) false false ≠
      experiment.parity.kernel (fun i => rewritten.law.spectrum (2,i)) false false := by
  norm_num [ParityBasis.kernel, experiment, parity, gated, rewritten, law, spectrum]

theorem register_depends_on_base :
    gated.law.register 2 false false 0 1 ≠ gated.law.register 2 true true 0 1 := by
  norm_num [gated, law, table, localGate]

theorem new_license_fails_before_rewrite :
    parity.nonemptyWord (fun m i => gated.law.spectrum (m,i)) 2 [0] ≠
      parity.nonemptyWord (fun m i => gated.law.spectrum (m,i)) 3 [0] := by
  intro h
  have hd := (parity.word_identity_iff (fun m i => gated.law.spectrum (m,i)) 2 3 [0] [0]).mp h ()
  norm_num [gated, law, spectrum] at hd

noncomputable def before : Effect → State
  | .gate => initial
  | .rewrite => gated
  | .terminal => rewritten
  | .earlier => packaged
  | .route => disclosed
  | .publication => licensed

noncomputable def after : Effect → State
  | .gate => gated
  | .rewrite => rewritten
  | .terminal => packaged
  | .earlier => disclosed
  | .route => licensed
  | .publication => published

private theorem adjacent_le (e : Effect) : (before e).profile ≤ (after e).profile := by
  cases e <;> apply capabilities_mono <;> decide

theorem adjacent_factorable (e : Effect) : D.Factorable (before e) (after e) := by
  cases e
  · exact fun ε hε => (gated_to_zero ε hε).trans (zero_to_rewritten ε hε)
  · exact fun ε _ => Relation.ReflTransGen.single ⟨.gate, gate_step ε⟩
  all_goals exact fun ε _ => finalCapabilitiesPhase D (adjacent_le _) rfl rfl

private theorem bit_ne_hidden : bit ≠ (⊤ : Setoid Cell) := by
  intro he
  have hh : bit.r 0 2 := he.symm ▸ (show (⊤ : Setoid Cell).r 0 2 from trivial)
  change (true : Bool) = false at hh
  contradiction

theorem omission_fails (e : Effect) (ε : ℚ) :
    ¬ D.Omitting e ε (before e) (after e) := by
  intro h
  cases e
  · have hl := h.law rfl
    have he := congrArg (fun l : PhysicalLaw Mark Unit Bool Cell => l.spectrum (2,())) hl
    norm_num [before, after, gated, rewritten, law, spectrum] at he
  · have hh := h.support
    let q : Proposal Mark Bool Cell := (2,false,false,0,1)
    have hm := Set.ext_iff.mp hh q
    change (0 : ℚ) < table false 2 false false 0 1 ↔
      (0 : ℚ) < table true 2 false false 0 1 at hm
    norm_num [table, localGate] at hm
  · have hx := h.licenses
    have he := Finset.ext_iff.mp hx true
    simp [before, after, disclosed, licensed, capabilities] at he
  · have hx := h.earlier 0 (by decide)
    have hh : (⊤ : Setoid Cell) = bit := hx
    exact bit_ne_hidden hh.symm
  · have hx := h.terminal
    have hh : (⊤ : Setoid Cell) = bit := hx
    exact bit_ne_hidden hh.symm
  · have hx := h.citations
    have he := Finset.ext_iff.mp hx true
    simp [before, after, licensed, published, capabilities] at he

theorem six_indispensable_on_one_source (e : Effect) :
    ∃ x y : State, D.Factorable x y ∧ ∀ ε : ℚ, ¬ D.Omitting e ε x y :=
  ⟨before e, after e, adjacent_factorable e, omission_fails e⟩

theorem single_edit_requires_all_six :
    D.Factorable initial published ∧ ∀ (e : Effect) (ε : ℚ), ¬ D.Omitting e ε initial published := by
  constructor
  · intro ε hε
    exact (adjacent_factorable .gate ε hε).trans ((adjacent_factorable .rewrite ε hε).trans
      ((adjacent_factorable .terminal ε hε).trans ((adjacent_factorable .earlier ε hε).trans
        ((adjacent_factorable .route ε hε).trans (adjacent_factorable .publication ε hε)))))
  · intro e ε h
    cases e
    · have he := congrFun h.spectrum (2,())
      norm_num [initial, published, law, spectrum] at he
    · have hm := Set.ext_iff.mp h.support ((2,false,false,0,1) : Proposal Mark Bool Cell)
      change (0 : ℚ) < table false 2 false false 0 1 ↔
        (0 : ℚ) < table true 2 false false 0 1 at hm
      norm_num [table, localGate] at hm
    · have he := Finset.ext_iff.mp h.licenses true
      simp [initial, published, capabilities] at he
    · have hh : (⊤ : Setoid Cell) = bit := h.earlier 0 (by decide)
      exact bit_ne_hidden hh.symm
    · have hh : (⊤ : Setoid Cell) = bit := h.terminal
      exact bit_ne_hidden hh.symm
    · have he := Finset.ext_iff.mp h.citations true
      simp [initial, published, capabilities] at he

private def branch (s : State) : ℚ × ℚ :=
  (s.law.spectrum (0,()), s.law.spectrum (1,()))

private theorem branch_held (s : State) (h : initial.profile ≤ s.profile) :
    BinaryObstruction.held (branch s) := by
  have hup := Capabilities.le_coordinates.mp h
  have hroute : false ∈ s.profile.licenses := hup.2.2.1 (by decide)
  have haudit : false ∈ s.profile.published := hup.2.2.2 (by decide)
  have hl := (experiment.license_measured s hroute).2
  have hb := experiment.calibration_value s haudit (show experiment.audit false =
    .calibration (1 : Mark) () (1/4) from rfl)
  have hf := (parity.word_identity_iff (fun m i => s.law.spectrum (m,i))
    0 1 [0] [1]).mp hl ()
  have bound (m : Mark) : |s.law.spectrum (m,())| ≤ 1/2 := by
    have hh := spectrum_budget s.legal.2.2.2.1 m
    simpa only [Fintype.sum_unique] using hh
  refine ⟨bound 0, bound 1, hb, (BinaryObstruction.wordIdentity_iff _ _).mpr ?_⟩
  simpa only [branch, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hf

def obstructionTolerance : ℚ :=
  experiment.δ * (1/2) / (2*(Fintype.card (Bool × Cell) : ℚ)+1)

theorem obstructionTolerance_value : obstructionTolerance = 1/272 := by
  norm_num [obstructionTolerance, experiment, Fintype.card_prod, Fintype.card_fin]

theorem obstructionTolerance_pos : 0 < obstructionTolerance := by
  rw [obstructionTolerance_value]
  norm_num

theorem comparable_obstruction : initial.profile ≤ opposite.profile := le_rfl

theorem obstruction_at_native_tolerance : ¬ D.Chain obstructionTolerance initial opposite := by
  intro hc
  have agree (s : State) (h : D.Chain obstructionTolerance initial s) : branch initial = branch s := by
    induction h with
    | refl => rfl
    | @tail x y hp hs ih =>
      obtain ⟨e, he⟩ := hs
      have hprofile := Protocol.Chain.profile_le (show D.Chain obstructionTolerance initial x from hp)
      have ha := branch_held x hprofile
      have hb := branch_held y (hprofile.trans he.profile_le)
      by_cases hkind : e = .rewrite
      · subst e
        have hh : x.profile = y.profile ∧ PhysicalNear D.kernel obstructionTolerance x.law y.law := by
          simpa [Protocol.Step] using he
        have hphys : (D.fiber x.profile).step D.δ D.κ D.ν D.reverse D.kernel
            obstructionTolerance x.law y.law := ⟨x.legal.2.2, hh.1 ▸ y.legal.2.2, hh.2⟩
        have hd := spectralModulus_for_physicalStep D.kernel D.δ_pos D.κ_lt_one
          (show (0 : ℚ) < 1/2 by norm_num) hphys
        have H := hd.2.2 ((0 : Mark), ())
        have heq : branch x = branch y := by
          rcases BinaryObstruction.held_two_laws ha with hu | hu <;>
            rcases BinaryObstruction.held_two_laws hb with hv | hv
          · exact hu.trans hv.symm
          · change |(branch x).1 - (branch y).1| < 1/2 at H
            rw [hu,hv] at H
            norm_num [BinaryObstruction.positiveLaw, BinaryObstruction.negativeLaw] at H
          · change |(branch x).1 - (branch y).1| < 1/2 at H
            rw [hu,hv] at H
            norm_num [BinaryObstruction.positiveLaw, BinaryObstruction.negativeLaw] at H
          · exact hu.trans hv.symm
        exact ih.trans heq
      · exact ih.trans (congrArg (fun f : Mark × Unit → ℚ => (f (0,()), f (1,())))
          (he.spectrum_eq hkind))
  have hs := congrArg Prod.fst (agree opposite hc)
  norm_num [branch, initial, opposite, law, spectrum] at hs

theorem no_factorization : ¬ D.Factorable initial opposite := by
  intro h
  exact obstruction_at_native_tolerance (h obstructionTolerance obstructionTolerance_pos)

/-- Any presentation of the native experiments that preserves the allowed
small moves and both endpoint readouts inherits this obstruction. -/
theorem obstruction_under_equivalent_presentation {A : Type*} (decode : A → State)
    (moves : A → A → Prop)
    (preserves : ∀ u v, moves u v → ∃ e, D.Step obstructionTolerance e (decode u) (decode v))
    {u v : A} (hu : decode u = initial) (hv : decode v = opposite) :
    ¬ Relation.ReflTransGen moves u v := by
  intro h
  have hp : D.Chain obstructionTolerance (decode u) (decode v) := h.lift decode preserves
  rw [hu,hv] at hp
  exact obstruction_at_native_tolerance hp

/-- A change of native presentation cannot remove the obstruction. It is enough
to preserve measured trials and capability readouts under the translation. -/
theorem obstruction_preserved_by_readouts
    {A B : Type*} (realizeA : A → State) (realizeB : B → State) (translate : A ≃ B)
    (profile : ∀ a, (realizeA a).profile = (realizeB (translate a)).profile)
    (trials : ∀ a, (realizeA a).law.marked experiment.parity =
      (realizeB (translate a)).law.marked experiment.parity)
    {u v : A} (hu : realizeA u = initial) (hv : realizeA v = opposite) :
    ¬ D.Factorable (realizeB (translate u)) (realizeB (translate v)) := by
  intro h
  have h' := (experiment.factorization_preserved_by_readouts realizeA realizeB
    translate profile trials u v).mpr h
  rw [hu, hv] at h'
  exact no_factorization h'

end MovingProjection.Example
