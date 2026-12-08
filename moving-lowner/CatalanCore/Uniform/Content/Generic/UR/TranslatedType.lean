module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherUnitAssignment
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeCompile
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeSpecial
public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSparsePrimes
public import CatalanCore.Uniform.Content.Machine.Assembly
public import CatalanCore.Arith.Growth
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Filter Finset

open Classical in
/-- CL02's and the unit law's proof-only offsets and bulk constants (their maxima);
neither is evaluated by the template. -/
private noncomputable def translatedModeData (D : TranslatedArmDesign)
    (M : TranslatedArmMode) : ℕ × ℝ := by
  classical
  exact if h : D.Covers ∧ M ∈ D.modes ∧ TranslatedArmContentLaw D ∧
      TranslatedUnitAssignmentLaw D then
    let law := h.2.2.1 M h.2.1
    let ulaw := h.2.2.2 M h.2.1
    (max law.choose ulaw.choose, max law.choose_spec.choose ulaw.choose_spec.choose)
  else (0, 1)

/-- The largest selected CL02 bulk constant, with a positive default. -/
noncomputable def translatedBulkL (D : TranslatedArmDesign) : ℝ :=
  (D.modes.map fun M => (translatedModeData D M).2).foldr max 1

open Classical in
/-- The union of conductor and selected CL02 bad primes. The size-zero set is empty,
as required by the machine's logarithmic bound at log(0+1)=0. -/
noncomputable def translatedBad (D : TranslatedArmDesign) (n : ℕ) : Finset ℕ := by
  classical
  exact if n = 0 then ∅ else
    armConductorPrimes D ∪ D.modes.toFinset.biUnion fun M =>
      armHigherBad D M (translatedModeData D M).1 n

/-- The translated content law in the machine's size coordinates. -/
noncomputable def translatedLaw : ContentLaw TranslatedArmDesign TranslatedArmDesign.Covers where
  compile := TranslatedArmDesign.compile
  scale := armScale
  scale_tendsto := translatedScale_tendsto
  valuation := translatedValuation
  bulk := fun D n p => p.Prime ∧ translatedBulkL D * n < (p : ℝ) ^ 2 ∧
    (p : ℝ) ≤ n * (translatedWindow D : ℝ)

private theorem translatedFoldMax_base {α : Type*} [LinearOrder α] (xs : List α) (a : α) :
    a ≤ xs.foldr max a := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right _ _)

private theorem translatedFoldMax_member {α : Type*} [LinearOrder α]
    (xs : List α) (a x : α) (hx : x ∈ xs) : x ≤ xs.foldr max a := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- The machine's bulk constant is positive even for an uncovered descriptor. -/
theorem translatedBulkL_pos (D : TranslatedArmDesign) : 0 < translatedBulkL D := by
  exact (show (0 : ℝ) < 1 by norm_num).trans_le (translatedFoldMax_base _ _)

/-- The computable window is positive even for an uncovered descriptor. -/
theorem translatedWindow_pos (D : TranslatedArmDesign) : 0 < translatedWindow D := by
  have h := translatedFoldMax_base (D.modes.map fun M => armModePrimeEnd D M) 1
  change (0 : ℚ) < ((D.modes.map fun M => armModePrimeEnd D M).foldr max 1 : ℕ)
  exact_mod_cast (show 0 < (D.modes.map fun M => armModePrimeEnd D M).foldr max 1 from
    (show 0 < 1 by decide).trans_le h)

/-- The machine's displayed bulk assumptions are exactly the law's bulk range. -/
theorem translatedBulk_cover (D : TranslatedArmDesign) (_hD : D.Covers)
    (k p : ℕ) (hp : p.Prime) (_hsp : p ∉ (armConductor D).primeFactors)
    (_hbad : p ∉ translatedBad D (armScale D k))
    (hlarge : translatedBulkL D * (armScale D k : ℝ) < (p : ℝ) ^ 2)
    (hwindow : (p : ℝ) ≤ (armScale D k : ℝ) * (translatedWindow D : ℝ)) :
    translatedLaw.bulk D (armScale D k) p :=
  ⟨hp, hlarge, hwindow⟩

open Classical in
private noncomputable def translatedBadOffsets (D : TranslatedArmDesign)
    (offset : TranslatedArmMode → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact if n = 0 then ∅ else armConductorPrimes D ∪
    D.modes.toFinset.biUnion (fun M => armHigherBad D M (offset M) n)

/-- Arbitrary finite per-mode offsets have logarithmic prime mass. -/
private theorem translatedBad_mass_offsets (D : TranslatedArmDesign) (offset : TranslatedArmMode → ℕ) :
    ∃ K : ℝ, ∀ n : ℕ, (∑ p ∈ translatedBadOffsets D offset n, Real.log (p : ℝ)) ≤
      K * Real.log ((n : ℝ) + 1) := by
  classical
  let C (M : TranslatedArmMode) :=
    (armFormulaBad_log_mass D M (offset M)).choose
  let F (M : TranslatedArmMode) :=
    ∑ p ∈ armHigherFixedPrimes D M, Real.log (p : ℝ)
  let A := ∑ p ∈ armConductorPrimes D, Real.log (p : ℝ)
  let K (M : TranslatedArmMode) := C M + F M / Real.log 2
  refine ⟨A / Real.log 2 + ∑ M ∈ D.modes.toFinset, K M, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hUnion (S T : Finset ℕ) :
      (∑ p ∈ S ∪ T, Real.log (p : ℝ)) ≤
        (∑ p ∈ S, Real.log (p : ℝ)) + ∑ p ∈ T, Real.log (p : ℝ) := by
    have he := Finset.sum_union_inter (s₁ := S) (s₂ := T)
      (f := fun p : ℕ => Real.log (p : ℝ))
    have hi : 0 ≤ ∑ p ∈ S ∩ T, Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    linarith
  have hFixed (S : Finset ℕ) (n : ℕ) (hn : 0 < n) :
      (∑ p ∈ S, Real.log (p : ℝ)) ≤
        ((∑ p ∈ S, Real.log (p : ℝ)) / Real.log 2) * Real.log ((n : ℝ) + 1) := by
    have hs : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hl : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n + 1 by omega))
    calc
      _ = ((∑ p ∈ S, Real.log (p : ℝ)) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (div_nonneg hs hlog2.le)
  intro n
  by_cases hn : n = 0
  · simp [translatedBadOffsets,hn]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hMode (M : TranslatedArmMode) :
      (∑ p ∈ armHigherBad D M (offset M) n, Real.log (p : ℝ)) ≤
        K M * Real.log ((n : ℝ) + 1) := by
    have hc := (armFormulaBad_log_mass D M (offset M)).choose_spec.2 n
    change (∑ p ∈ armFormulaBad D M (offset M) n, Real.log (p : ℝ)) ≤
      C M * Real.log ((n : ℝ)+1) at hc
    calc
      _ ≤ (∑ p ∈ armFormulaBad D M (offset M) n, Real.log (p : ℝ)) + F M :=
        hUnion (armFormulaBad D M (offset M) n) (armHigherFixedPrimes D M)
      _ ≤ C M * Real.log ((n : ℝ) + 1) + F M := by linarith only [hc]
      _ ≤ C M * Real.log ((n : ℝ) + 1) + (F M / Real.log 2) *
          Real.log ((n : ℝ) + 1) := by
          have hf := hFixed (armHigherFixedPrimes D M) n hn'
          change F M ≤ (F M / Real.log 2) * Real.log ((n : ℝ)+1) at hf
          linarith only [hf]
      _ = K M * Real.log ((n : ℝ) + 1) := by dsimp [K]; ring
  have hModes := CatalanCore.Arith.GrowthData.sum_biUnion_le_aux D.modes.toFinset
    (fun M => armHigherBad D M (offset M) n)
    (fun p : ℕ => Real.log (p : ℝ)) Real.log_natCast_nonneg
  calc
    _ ≤ A + ∑ p ∈ D.modes.toFinset.biUnion
        (fun M => armHigherBad D M (offset M) n), Real.log (p : ℝ) := by
      simpa only [translatedBadOffsets,if_neg hn] using hUnion (armConductorPrimes D) _
    _ ≤ A + ∑ M ∈ D.modes.toFinset,
        ∑ p ∈ armHigherBad D M (offset M) n, Real.log (p : ℝ) :=
      by linarith only [hModes]
    _ ≤ A + ∑ M ∈ D.modes.toFinset, K M * Real.log ((n : ℝ) + 1) :=
      by
        have hs := Finset.sum_le_sum (s := D.modes.toFinset) (fun M _ => hMode M)
        linarith only [hs]
    _ ≤ (A / Real.log 2) * Real.log ((n : ℝ) + 1) +
        ∑ M ∈ D.modes.toFinset, K M * Real.log ((n : ℝ) + 1) :=
      by
        have hf := hFixed (armConductorPrimes D) n hn'
        change A ≤ (A / Real.log 2) * Real.log ((n : ℝ)+1) at hf
        linarith only [hf]
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The selected exceptional sets have logarithmic total prime mass. -/
theorem translatedBad_mass (D : TranslatedArmDesign) (_hD : D.Covers) :
    ∃ K : ℝ, ∀ n, (∑ p ∈ translatedBad D n, Real.log (p : ℝ)) ≤
      K * Real.log ((n : ℝ) + 1) := by
  simpa only [translatedBad,translatedBadOffsets] using
    translatedBad_mass_offsets D (fun M => (translatedModeData D M).1)



private theorem translatedWitness_le (v : WithTop ℤ) (a : ℝ)
    (h : ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧ a ≤ w) :
    (a : EReal) ≤ valE (intValQ v) := by
  obtain ⟨w, hw, ha⟩ := h
  exact (EReal.coe_le_coe_iff.mpr ha).trans (by
    simpa only [Function.comp_apply, valE_int] using valE_int_monotone hw)

abbrev TranslatedPivotFamily :=
  TranslatedArmDesign → TranslatedArmMode → ℕ → ℚ → ArmHigherPivotShape →
    List (List ℕ × List ℕ)

open Classical in
/-- The score seed: the density, maxed with the negated unit charge under the unit guard. -/
noncomputable def translatedUnitSeed (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : ℝ := by
  classical
  exact if armHigherUnitGuard D M u x then
      max (armHigherDensity D M (u : ZMod (armConductor D)) (x : ℝ))
        (-(armHigherUnitPaperCharge D M u x : ℝ))
    else armHigherDensity D M (u : ZMod (armConductor D)) (x : ℝ)

section FamilyAssembly
variable (Family : TranslatedPivotFamily)

open Classical in
/-- The exact ledger mode-score formula, exposed for defeq producer instantiation. -/
noncomputable def translatedModeScoreFormula (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) : ℝ := by
  classical
  exact (armHigherPivots D M u x).foldl
    (fun s Q => if armHigherPivotAdmitted D M u x Q then
      (Family D M u x Q).foldl
        (fun t v => max t (-(armHigherPivotCharge D M u x Q v.1 v.2 : ℝ))) s
      else s)
    (translatedUnitSeed D M u x)

private theorem translatedFamilyFold_property (P : ℝ → Prop)
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (vs : List (List ℕ × List ℕ)) (a : ℝ)
    (ha : P a)
    (hvs : ∀ v ∈ vs, P (-(armHigherPivotCharge D M u x Q v.1 v.2 : ℝ))) :
    P (vs.foldl (fun t v => max t (-(armHigherPivotCharge D M u x Q v.1 v.2 : ℝ))) a) := by
  induction vs generalizing a with
  | nil => exact ha
  | cons v vs ih =>
    apply ih
    · dsimp only
      rcases le_total a (-(armHigherPivotCharge D M u x Q v.1 v.2 : ℝ)) with h | h
      · simpa only [max_eq_right h] using hvs v List.mem_cons_self
      · simpa only [max_eq_left h] using ha
    · intro w hw
      exact hvs w (List.mem_cons_of_mem v hw)

open Classical in
private theorem translatedScoreFold_property (P : ℝ → Prop) (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Qs : List ArmHigherPivotShape) (a : ℝ)
    (ha : P a)
    (hQs : ∀ Q ∈ Qs, armHigherPivotAdmitted D M u x Q →
      ∀ t, P t → P ((Family D M u x Q).foldl
        (fun s v => max s (-(armHigherPivotCharge D M u x Q v.1 v.2 : ℝ))) t)) :
    P (Qs.foldl (fun s Q => if armHigherPivotAdmitted D M u x Q then
      (Family D M u x Q).foldl
        (fun t v => max t (-(armHigherPivotCharge D M u x Q v.1 v.2 : ℝ))) s
      else s) a) := by
  classical
  induction Qs generalizing a with
  | nil => exact ha
  | cons Q Qs ih =>
    apply ih
    · dsimp only
      by_cases hA : armHigherPivotAdmitted D M u x Q
      · rw [if_pos hA]
        exact hQs Q List.mem_cons_self hA a ha
      · simpa only [if_neg hA] using ha
    · intro R hR
      exact hQs R (List.mem_cons_of_mem Q hR)

open Classical in
/-- The unit seed's witness: `n * max a b = max (n * a) (n * b)`, then `contentWitness_max`. -/
theorem translatedUnitSeed_witness (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n u : ℕ) (x : ℚ) (v : WithTop ℤ)
    (hBase : ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      (n : ℝ)*armHigherDensity D M (u : ZMod (armConductor D)) (x : ℝ) -
        (armHigherDebit D M : ℝ) ≤ w)
    (hUnit : armHigherUnitGuard D M u x → ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      -(n : ℝ) * (armHigherUnitPaperCharge D M u x : ℝ) - (armHigherDebit D M : ℝ) ≤ w) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      (n : ℝ)*translatedUnitSeed D M u x - (armHigherDebit D M : ℝ) ≤ w := by
  classical
  unfold translatedUnitSeed
  by_cases hG : armHigherUnitGuard D M u x
  · rw [if_pos hG]
    obtain ⟨w, hw, h⟩ := contentWitness_max v _ _ hBase (hUnit hG)
    refine ⟨w, hw, le_of_eq_of_le ?_ h⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_max_of_nonneg _ _ hn, ← max_sub_sub_right, neg_mul, mul_neg]
  · rw [if_neg hG]
    exact hBase

/-- CL02's envelope, the unit assignment and every feasible family vector bound the v3
finite proxy score. -/
theorem translatedModeScore_witness_of (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n u : ℕ) (x : ℚ) (v : WithTop ℤ)
    (hFamily : ∀ Q ∈ armHigherPivots D M u x, armHigherPivotAdmitted D M u x Q →
      ∀ w ∈ Family D M u x Q, armHigherFeasible D M u x Q w.1 w.2)
    (hBase : ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      (n : ℝ)*armHigherDensity D M (u : ZMod (armConductor D)) (x : ℝ) -
        (armHigherDebit D M : ℝ) ≤ w)
    (hUnit : armHigherUnitGuard D M u x → ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      -(n : ℝ) * (armHigherUnitPaperCharge D M u x : ℝ) - (armHigherDebit D M : ℝ) ≤ w)
    (hPivot : ∀ Q ∈ armHigherPivots D M u x, armHigherPivotAdmitted D M u x Q →
      ∀ ur uc : List ℕ, armHigherFeasible D M u x Q ur uc →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
        -(n : ℝ)*(armHigherPivotCharge D M u x Q ur uc : ℝ) -
          (armHigherDebit D M : ℝ) ≤ w) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      (n : ℝ)*translatedModeScoreFormula Family D M u x -
        (armHigherDebit D M : ℝ) ≤ w := by
  classical
  apply translatedScoreFold_property Family
    (fun s => ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      (n : ℝ)*s-(armHigherDebit D M : ℝ) ≤ w) D M u x _ _
    (translatedUnitSeed_witness D M n u x v hBase hUnit)
  intro Q hQ hA t ht
  apply translatedFamilyFold_property
    (fun s => ∃ w : ℤ, (w : WithTop ℤ) ≤ v ∧
      (n : ℝ)*s-(armHigherDebit D M : ℝ) ≤ w)
    D M u x Q (Family D M u x Q) t ht
  intro w hw
  simpa only [mul_neg,neg_mul] using
    hPivot Q hQ hA w.1 w.2 (hFamily Q hQ hA w hw)

#print axioms translatedModeScore_witness_of

private theorem translatedModeData_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) (hLaw : TranslatedArmContentLaw D)
    (hULaw : TranslatedUnitAssignmentLaw D) :
    translatedModeData D M =
      (max (hLaw M hM).choose (hULaw M hM).choose,
        max (hLaw M hM).choose_spec.choose (hULaw M hM).choose_spec.choose) := by
  classical
  unfold translatedModeData
  rw [dif_pos ⟨hD,hM,hLaw,hULaw⟩]

private theorem translatedModeData_spec (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) (hLaw : TranslatedArmContentLaw D)
    (hULaw : TranslatedUnitAssignmentLaw D) :
    0 < (translatedModeData D M).2 ∧
    ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ) / n
      0 < n → (translatedModeData D M).2 * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M (translatedModeData D M).1 n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
        (∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
          (n : ℝ) * armHigherDensity D M u (x : ℝ) - (armHigherDebit D M : ℝ) ≤ w) ∧
        (∀ Q ∈ armHigherPivots D M u.val x, armHigherPivotAdmitted D M u.val x Q →
          ∀ ur uc : List ℕ, armHigherFeasible D M u.val x Q ur uc →
            ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
              -(n : ℝ) * (armHigherPivotCharge D M u.val x Q ur uc : ℝ)
                - (armHigherDebit D M : ℝ) ≤ w) ∧
        (armHigherUnitGuard D M u.val x →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            -(n : ℝ) * (armHigherUnitPaperCharge D M u.val x : ℝ)
              - (armHigherDebit D M : ℝ) ≤ w) := by
  rw [translatedModeData_eq D M hD hM hLaw hULaw]
  obtain ⟨hc, h1⟩ := (hLaw M hM).choose_spec.choose_spec
  obtain ⟨hd, h2⟩ := (hULaw M hM).choose_spec.choose_spec
  refine ⟨lt_max_of_lt_left hc, ?_⟩
  intro k p hp
  dsimp only
  intro hn hL hEnd hCond hBad del hlen hval
  have hL1 : (hLaw M hM).choose_spec.choose * (armScale D k : ℝ) < (p : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans_lt hL
  have hL2 : (hULaw M hM).choose_spec.choose * (armScale D k : ℝ) < (p : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans_lt hL
  have hB1 : p ∉ armHigherBad D M (hLaw M hM).choose (armScale D k) :=
    fun h => hBad (higherBadOffset_mono D M (le_max_left _ _) h)
  have hB2 : p ∉ armHigherBad D M (hULaw M hM).choose (armScale D k) :=
    fun h => hBad (higherBadOffset_mono D M (le_max_right _ _) h)
  have A := h1 k p hn hL1 hEnd hCond hB1 del hlen hval
  exact ⟨A.1, A.2, h2 k p hn hL2 hEnd hCond hB2 del hlen hval⟩

private theorem translatedBulkL_mode (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) : (translatedModeData D M).2 ≤ translatedBulkL D :=
  translatedFoldMax_member _ 1 _ (List.mem_map.mpr ⟨M,hM,rfl⟩)

private theorem translatedBad_mode (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (hn : n ≠ 0) (hM : M ∈ D.modes) :
    armHigherBad D M (translatedModeData D M).1 n ⊆ translatedBad D n := by
  classical
  intro p hp
  simp only [translatedBad,if_neg hn,Finset.mem_union,Finset.mem_biUnion]
  exact Or.inr ⟨M,List.mem_toFinset.mpr hM,hp⟩

private theorem translatedBad_conductor (D : TranslatedArmDesign) (n : ℕ) (hn : n ≠ 0) :
    armConductorPrimes D ⊆ translatedBad D n := by
  classical
  intro p hp
  simpa only [translatedBad,if_neg hn] using
    (Finset.mem_union_left (D.modes.toFinset.biUnion (fun M =>
      armHigherBad D M (translatedModeData D M).1 n)) hp)

private theorem translatedFoldValuation_lower {α : Type*} (xs : List α)
    (v : α → WithTop ℤ) (A : EReal)
    (h : ∀ a ∈ xs, A ≤ valE (intValQ (v a))) :
    A ≤ valE (intValQ (xs.foldr (fun a b => min (v a) b) ⊤)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases le_total (v a) (xs.foldr (fun a b => min (v a) b) ⊤) with hab | hba
    · rw [min_eq_left hab]
      exact h a (List.mem_cons_self)
    · rw [min_eq_right hba]
      exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))



/-- Outside conductor primes the physical prime residue is one of the row's
enumerated unit classes, as required by v3.1 family feasibility. -/
theorem translatedPrime_unit_class (D : TranslatedArmDesign) (p : ℕ)
    (hp : p.Prime) (hc : p ∉ armConductorPrimes D) :
    p % armConductor D ∈ lownerArmUnits D.shifts := by
  let d := armConductor D
  have hd : 0 < d := armConductor_pos D
  haveI : NeZero d := ⟨hd.ne'⟩
  have hn : ¬p ∣ d := fun h => hc (hp.mem_primeFactors h hd.ne')
  let z : ZMod d := p
  have hu : IsUnit ((z.val : ℕ) : ZMod d) := by
    rw [ZMod.natCast_zmod_val]
    exact (ZMod.isUnit_iff_coprime p d).mpr ((hp.coprime_iff_not_dvd).mpr hn)
  have hCoprime := (ZMod.isUnit_iff_coprime z.val d).mp hu
  have hmem : z.val ∈ lownerArmUnits D.shifts := by
    unfold lownerArmUnits
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (ZMod.val_lt z),beq_iff_eq.mpr hCoprime⟩
  simpa only [z,ZMod.val_natCast] using hmem

/-- T3 from CL02, the exact template-to-mode score comparison and the mode exterior bound. -/
theorem translatedTemplate_le_valuation_of
    (E : PointForm → ℕ → GExpr)
    (hDisc : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (n p : ℕ), 0 < n → p.Prime →
      p % armConductor D ∈ lownerArmUnits D.shifts →
      (E D.compile (p%armConductor D)).disc n p ≤
        (n : ℝ)*translatedModeScoreFormula Family D M (p%armConductor D) ((p : ℚ)/n) -
          (armHigherDebit D M : ℝ))
    (hBeyond : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ) (x : ℚ),
      (armModePrimeEnd D M : ℚ) < x → translatedModeScoreFormula Family D M u x = 0)
    (hExterior : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (n p : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      n*armModePrimeEnd D M < p → 0 ≤ armNativeValuation D M n deleted p)
    (hFamilyFeasible : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ), u ∈ lownerArmUnits D.shifts →
      ∀ (x : ℚ) (Q : ArmHigherPivotShape), Q ∈ armHigherPivots D M u x → armHigherPivotAdmitted D M u x Q →
      ∀ v ∈ Family D M u x Q, armHigherFeasible D M u x Q v.1 v.2)
    (D : TranslatedArmDesign) (hD : D.Covers) (hLaw : TranslatedArmContentLaw D)
    (hULaw : TranslatedUnitAssignmentLaw D)
    (k p : ℕ) (hp : p.Prime) (hBulk : translatedLaw.bulk D (armScale D k) p)
    (_hSpecial : p ∉ (armConductor D).primeFactors)
    (hBad : p ∉ translatedBad D (armScale D k)) :
    ((E D.compile (p%armConductor D)).disc (armScale D k) p : EReal) ≤
      valE (intValQ (translatedValuation D (armScale D k) p)) := by
  classical
  let n := armScale D k
  have hn : 0 < n := Nat.mul_pos hD.1 (Nat.succ_pos k)
  have hn0 : n ≠ 0 := hn.ne'
  haveI : Fact p.Prime := ⟨hp⟩
  have hConductor : p ∉ armConductorPrimes D :=
    fun h => hBad (translatedBad_conductor D n hn0 h)
  have hUnit := translatedPrime_unit_class D p hp hConductor
  apply translatedFoldValuation_lower
  intro member hmember
  obtain ⟨M,hM,hmember⟩ := List.mem_flatMap.mp hmember
  obtain ⟨del,hdel,he⟩ := List.mem_map.mp hmember
  cases he
  obtain ⟨hsub,hlen⟩ := List.mem_filter.mp hdel
  have hLength : del.length ≤ D.depth := by simpa only [decide_eq_true_eq] using hlen
  have hValid : ∀ t ∈ del, t < n := by
    intro t ht
    exact List.mem_range.mp ((List.mem_sublists.mp hsub).subset ht)
  have hT := hDisc D hD M hM n p hn hp hUnit
  by_cases hEnd : p ≤ n*armModePrimeEnd D M
  · have hModeBad : p ∉ armHigherBad D M (translatedModeData D M).1 n :=
      fun h => hBad (translatedBad_mode D M n hn0 hM h)
    have hLarge : (translatedModeData D M).2*n < (p : ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (translatedBulkL_mode D M hM) (Nat.cast_nonneg n)).trans_lt hBulk.2.1
    have hLocal := (translatedModeData_spec D M hD hM hLaw hULaw).2 k p hn hLarge hEnd
      hConductor hModeBad del hLength hValid
    have hBase : ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n del p ∧
      (n : ℝ)*armHigherDensity D M ((p%armConductor D : ℕ) : ZMod (armConductor D))
        (((p : ℚ)/n : ℚ) : ℝ) - (armHigherDebit D M : ℝ) ≤ w := by
      simpa only [ZMod.natCast_mod] using hLocal.1
    have hPivot := hLocal.2.1
    simp only [ZMod.val_natCast] at hPivot
    have hUnitW := hLocal.2.2
    simp only [ZMod.val_natCast] at hUnitW
    have hScore := translatedModeScore_witness_of Family D M n (p%armConductor D)
      ((p : ℚ)/n) (armNativeValuation D M n del p)
      (hFamilyFeasible D hD M hM (p%armConductor D) hUnit ((p : ℚ)/n)) hBase hUnitW hPivot
    exact (EReal.coe_le_coe_iff.mpr hT).trans (translatedWitness_le _ _ hScore)
  · have hGt : n*armModePrimeEnd D M < p := Nat.lt_of_not_ge hEnd
    have hx : (armModePrimeEnd D M : ℚ) < (p : ℚ)/n := by
      apply (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
      exact_mod_cast (show armModePrimeEnd D M*n < p from by simpa only [Nat.mul_comm] using hGt)
    rw [hBeyond D hD M hM _ _ hx,mul_zero,zero_sub] at hT
    have hT0 : (E D.compile (p%armConductor D)).disc n p ≤ 0 :=
      hT.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    have hV := hExterior D hD M hM n p del hn hp hLength hValid hGt
    have hVE : (0 : EReal) ≤ valE (intValQ (armNativeValuation D M n del p)) := by
      have h0 : valE (intValQ (0 : WithTop ℤ)) = (0 : EReal) := by
        change valE (intValQ ((0 : ℤ) : WithTop ℤ)) = 0
        rw [valE_int]
        simp only [Int.cast_zero,EReal.coe_zero]
      simpa only [Function.comp_apply,h0] using valE_int_monotone hV
    exact (EReal.coe_le_coe_iff.mpr hT0).trans hVE

#print axioms translatedTemplate_le_valuation_of

private theorem translatedFoldValuation_nonneg {α : Type*} (xs : List α)
    (v : α → WithTop ℤ) (h : ∀ a ∈ xs, 0 ≤ v a) :
    0 ≤ xs.foldr (fun a b => min (v a) b) ⊤ := by
  induction xs with
  | nil => exact le_top
  | cons a xs ih =>
    exact le_min (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- The computable largest window converts the mode exterior facts into T5's package field. -/
theorem translatedExterior_of_mode
    (hModeExterior : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (n p : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      n*armModePrimeEnd D M < p → 0 ≤ armNativeValuation D M n deleted p)
    (D : TranslatedArmDesign) (hD : D.Covers) (k p : ℕ) (hp : p.Prime)
    (hOutside : (armScale D k : ℝ)*(translatedWindow D : ℝ) < p) :
    0 ≤ translatedValuation D (armScale D k) p := by
  let n := armScale D k
  have hn : 0 < n := Nat.mul_pos hD.1 (Nat.succ_pos k)
  apply translatedFoldValuation_nonneg
  intro member hmember
  obtain ⟨M,hM,hmember⟩ := List.mem_flatMap.mp hmember
  obtain ⟨del,hdel,he⟩ := List.mem_map.mp hmember
  cases he
  obtain ⟨hsub,hlen⟩ := List.mem_filter.mp hdel
  have hLength : del.length ≤ D.depth := by simpa only [decide_eq_true_eq] using hlen
  have hValid : ∀ t ∈ del, t < n := fun t ht =>
    List.mem_range.mp ((List.mem_sublists.mp hsub).subset ht)
  have hWindow : (armModePrimeEnd D M : ℚ) ≤ translatedWindow D := by
    unfold translatedWindow
    exact_mod_cast (translatedFoldMax_member (D.modes.map (armModePrimeEnd D)) 1
      (armModePrimeEnd D M) (List.mem_map.mpr ⟨M,hM,rfl⟩))
  have hWindowR : (armModePrimeEnd D M : ℝ) ≤ (translatedWindow D : ℝ) := by
    exact_mod_cast hWindow
  have hEndR : (n : ℝ)*(armModePrimeEnd D M : ℝ) < p :=
    (mul_le_mul_of_nonneg_left hWindowR (Nat.cast_nonneg n)).trans_lt hOutside
  have hEnd : n*armModePrimeEnd D M < p := by exact_mod_cast hEndR
  exact hModeExterior D hD M hM n p del hn hp hLength hValid hEnd

#print axioms translatedExterior_of_mode

/-- Direct construction-type assembly with exactly the paused producer proof fields. -/
noncomputable def translatedType_of
    (E : PointForm → ℕ → GExpr) (S : TranslatedArmDesign → ℕ → ℕ → ℝ)
    (hLaw : ∀ D : TranslatedArmDesign, D.Covers → TranslatedArmContentLaw D)
    (hULaw : ∀ D : TranslatedArmDesign, D.Covers → TranslatedUnitAssignmentLaw D)
    (hFamilyFeasible : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ), u ∈ lownerArmUnits D.shifts →
      ∀ (x : ℚ) (Q : ArmHigherPivotShape), Q ∈ armHigherPivots D M u x → armHigherPivotAdmitted D M u x Q →
      ∀ v ∈ Family D M u x Q, armHigherFeasible D M u x Q v.1 v.2)
    (hDisc : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (n p : ℕ), 0 < n → p.Prime →
      p % armConductor D ∈ lownerArmUnits D.shifts →
      (E D.compile (p%armConductor D)).disc n p ≤
        (n : ℝ)*translatedModeScoreFormula Family D M (p%armConductor D) ((p : ℚ)/n) -
          (armHigherDebit D M : ℝ))
    (hBeyond : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ) (x : ℚ),
      (armModePrimeEnd D M : ℚ) < x → translatedModeScoreFormula Family D M u x = 0)
    (hModeExterior : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (n p : ℕ) (deleted : List ℕ),
      0 < n → p.Prime → deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      n*armModePrimeEnd D M < p → 0 ≤ armNativeValuation D M n deleted p)
    (hWF : ∀ D : TranslatedArmDesign, D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        (E D.compile u).WFCore (translatedWindow D))
    (hTail : ∀ D : TranslatedArmDesign, D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        GExpr.tailEmit (E D.compile u) (translatedWindow D) ≠ none)
    (hExceptional : ∀ D : TranslatedArmDesign, D.Covers →
      GuardedFormulaExceptional (armScale D) (translatedWindow D)
        (armConductor D).primeFactors (translatedValuation D))
    (hRate : ∀ D : TranslatedArmDesign, D.Covers →
      ∀ p ∈ (armConductor D).primeFactors,
      Tendsto (fun n : ℕ => S D n p/(n : ℝ)^2) atTop (nhds 0))
    (hSpecialBelow : ∀ D : TranslatedArmDesign, D.Covers →
      ∀ (k p : ℕ), p ∈ (armConductor D).primeFactors →
      (p : ℝ) ≤ (armScale D k : ℝ)*(translatedWindow D : ℝ) →
      (S D (armScale D k) p : EReal) ≤
        valE (intValQ (translatedValuation D (armScale D k) p))) :
    ConstructionType GExpr.tailEmit translatedLaw where
  conductor := armConductor
  conductor_pos := armConductor_pos
  window := translatedWindow
  window_pos := translatedWindow_pos
  special := fun D => (armConductor D).primeFactors
  specialList := fun D => (armConductor D).primeFactorsList.dedup
  specialList_nodup := translatedSpecialList_nodup
  specialList_toFinset := translatedSpecialList_toFinset
  special_prime := translatedSpecial_prime
  conductor_special := translatedConductor_special
  template := E
  template_wf := hWF
  bad := translatedBad
  bad_mass := translatedBad_mass
  bulkL := translatedBulkL
  bulkL_pos := translatedBulkL_pos
  bulk_cover := translatedBulk_cover
  template_le_valuation := fun D hD k p hp hBulk hSpecial hBad =>
    translatedTemplate_le_valuation_of Family E hDisc hBeyond hModeExterior hFamilyFeasible D hD (hLaw D hD)
      (hULaw D hD) k p hp hBulk hSpecial hBad
  tail_ok := hTail
  exterior := translatedExterior_of_mode hModeExterior
  exceptional := hExceptional
  specialScore := S
  specialRate := fun _ _ => 0
  specialRate_tendsto := by simpa only [Rat.cast_zero] using hRate
  special_below := hSpecialBelow

#print axioms translatedType_of


/-- The v3 direct type value: the only pivot input is feasibility of the
producer's finite family; no optimizer persistence or exact-min regression is a gate. -/
noncomputable def translatedType_of_template
    (E : PointForm → ℕ → GExpr)
    (hLaw : ∀ D : TranslatedArmDesign, D.Covers → TranslatedArmContentLaw D)
    (hULaw : ∀ D : TranslatedArmDesign, D.Covers → TranslatedUnitAssignmentLaw D)
    (hFamilyFeasible : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ), u ∈ lownerArmUnits D.shifts →
      ∀ (x : ℚ) (Q : ArmHigherPivotShape), Q ∈ armHigherPivots D M u x → armHigherPivotAdmitted D M u x Q →
      ∀ v ∈ Family D M u x Q, armHigherFeasible D M u x Q v.1 v.2)
    (hDisc : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (n p : ℕ), 0 < n → p.Prime →
      p % armConductor D ∈ lownerArmUnits D.shifts →
      (E D.compile (p%armConductor D)).disc n p ≤
        (n : ℝ)*translatedModeScoreFormula Family D M (p%armConductor D) ((p : ℚ)/n) -
          (armHigherDebit D M : ℝ))
    (hBeyond : ∀ (D : TranslatedArmDesign), D.Covers →
      ∀ M ∈ D.modes, ∀ (u : ℕ) (x : ℚ),
      (armModePrimeEnd D M : ℚ) < x → translatedModeScoreFormula Family D M u x = 0)
    (hWF : ∀ D : TranslatedArmDesign, D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        (E D.compile u).WFCore (translatedWindow D))
    (hTail : ∀ D : TranslatedArmDesign, D.Covers →
      ∀ u < armConductor D, Nat.Coprime u (armConductor D) →
        GExpr.tailEmit (E D.compile u) (translatedWindow D) ≠ none) :
    ConstructionType GExpr.tailEmit translatedLaw :=
  translatedType_of Family E translatedSpecialScore hLaw hULaw hFamilyFeasible hDisc hBeyond
    translatedMode_exterior hWF hTail translatedExceptional
    translatedSpecialRate_tendsto translatedSpecial_below

#print axioms translatedModeScoreFormula
#print axioms translatedModeScore_witness_of
#print axioms translatedTemplate_le_valuation_of
#print axioms translatedType_of_template
#print axioms translatedBulkL
#print axioms translatedBad
#print axioms translatedLaw
#print axioms translatedBulkL_pos
#print axioms translatedWindow_pos
#print axioms translatedBulk_cover
#print axioms translatedBad_mass

end FamilyAssembly
end CatalanCore.Uniform.Content.Generic.UR
