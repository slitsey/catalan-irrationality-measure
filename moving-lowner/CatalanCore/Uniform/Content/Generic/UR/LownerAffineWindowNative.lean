module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineFoldedHead
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineInteriorCentre
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeDigitsRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeDigitsRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePrefixSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineNativeLeading

public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private theorem affineCovers_heads (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (u : ℕ) :
    (lownerAffineClass A M u).geometry.heads = (lownerArmClass (A.specialize T) M u).heads := by
  unfold lownerAffineClass lownerArmClass
  rw [A.specialize_shifts T hT]

private theorem affineCovers_periods (A : TranslatedArmAffineDesign) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (u : ℕ) :
    (lownerAffineClass A M u).geometry.periods = (lownerArmClass (A.specialize T) M u).periods := by
  unfold lownerAffineClass lownerArmClass
  rw [A.specialize_shifts T hT]
  rfl

private def affineWindowTermDigit (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) (src : AffineTerm) : AffineDigit :=
  let f := i.floors[src.label]?.getD 0
  let k := lownerArmDigitCount w src.label j a.geometry.periods f
  ((affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms) src)[k]?).getD
    AffineDigit.zero

/-- The digit sum at a window label, before the same list is packed into
the strict producer's rows and columns. -/
def affineWindowDigitAt (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) : AffineDigit :=
  a.terms.foldl (fun total src => total.plus (affineWindowTermDigit a i w j src)) AffineDigit.zero

private theorem read_window_fold (xs : List AffineTerm) (f : AffineTerm → AffineDigit)
    (z : AffineDigit) (linear deriv : Bool) :
    (readAffineDigit linear deriv (xs.foldl (fun a x => a.plus (f x)) z) : ℚ) =
      (readAffineDigit linear deriv z : ℚ) + (xs.map fun t => (readAffineDigit linear deriv (f t) : ℚ)).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, readAffineDigit_plus, Int.cast_add, List.map_cons, List.sum_cons, add_assoc]

/-- At each retained physical node, both coefficients of the computed
window digit are the exact common scaling of the native leading prefix. -/
theorem affineWindowDigitAt_native (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (hM : M ∈ A.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd (A.specialize T) M) ^ 2 * n < p ^ 2)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (σ : Fin p) (j b : ℕ) (deleted : List ℕ)
    (hNode : σ.val + p * j < n + 2 * armModeSuffixAt M n)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b)
    (linear deriv : Bool) :
    let D := A.specialize T
    let u := (p : ZMod (armConductor D)).val
    let a := lownerAffineClass A M u
    let ar := lownerArmClass D M u
    let x := (p : ℚ) / n
    ar.lowerEnd < x → ArmClassCutRead ar x i →
    (readAffineDigit linear deriv (affineWindowDigitAt a i w j) : ℚ) =
      (affineDigitScale a : ℚ) * (affineWeightDenominator a.terms : ℚ) *
        armAffineLeadingPrefix A M p n ((σ.val + p * j : ℕ) : ℤ) linear deriv := by
  dsimp only
  intro hAbove hRead
  let D := A.specialize T
  let u := (p : ZMod (armConductor D)).val
  let a := lownerAffineClass A M u
  let ar := lownerArmClass D M u
  let scale : ℚ := (affineDigitScale a : ℚ) * (affineWeightDenominator a.terms : ℚ)
  let N := range (σ.val + p * j)
  let pick (t : ℚ × ℕ × (ℚ × ℚ)) : Option AffineTerm :=
    (a.geometry.heads.find? fun h => h.shift == t.1).map fun h => ⟨h.label, h.phase, t.2.2⟩
  let F (src : AffineTerm) : ℚ := readAffineDigit linear deriv (affineWindowTermDigit a i w j src)
  let V (k : ℕ) (t : ℚ × ℕ × (ℚ × ℚ)) : ℚ :=
    lownerLambdaLeadingTerm p (k + armModeMoveAt M n t.1) (affinePoleOrder deriv)
      (affinePoleOrder deriv) t.1 (affinePoleWeight deriv (if linear then t.2.2.2 else t.2.2.1))
  have hTerms : a.terms = A.collectedTerms.filterMap pick := by
    unfold a lownerAffineClass pick
    rfl
  have hHeads : a.geometry.heads = ar.heads := affineCovers_heads A T hT M u
  have hPeriods : a.geometry.periods = ar.periods := affineCovers_periods A T hT M u
  have hS (t : ℚ × ℕ × (ℚ × ℚ)) (ht : t ∈ A.collectedTerms) :
      ∃ src, pick t = some src ∧ F src = scale * (∑ k ∈ N, V k t) := by
    let r : ℚ × ℕ × ℚ := (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)
    have hr : r ∈ D.collectedTerms := by
      change r ∈ (A.specialize T).collectedTerms
      rw [A.collectedTerms_specialize T hT]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    have hR : r.2.2 ≠ 0 := hT t ht
    have hs : r.1 ∈ D.shifts := by
      simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
        (List.mem_map.mpr ⟨r, hr, rfl⟩ : r.1 ∈ D.collectedTerms.map Prod.fst)
    obtain ⟨head, hHead, hFind, hShift⟩ := armClass_found_head D M u r.1 hs
    let src : AffineTerm := ⟨head.label, head.phase, t.2.2⟩
    have hPick : pick t = some src := by
      have hFind' : (ar.heads.find? fun h => h.shift == t.1) = some head := hFind
      simp only [pick, hHeads, hFind', Option.map_some, src]
    have hm : src ∈ a.terms := hTerms.symm ▸ List.mem_filterMap.mpr ⟨t, ht, hPick⟩
    let m := lownerArmDigitCount w head.label j a.geometry.periods (i.floors[head.label]?.getD 0)
    let c : ℚ := if linear then t.2.2.2 else t.2.2.1
    have hm' : m ≤ a.geometry.periods := min_le_left _ _
    have hPhase := (affineTerm_phase_bounds A M u src hm).1
    have hWeights := affineWeight_den_dvd a.terms src hm
    have hDigits (k : ℕ) (hk : k < a.geometry.periods) (e : ℕ) (he : e = 1 ∨ e = 2) :
        (src.phase.den * k + src.phase.num.natAbs) ^ e ∣ affineDigitScale a := by
      unfold affineDigitScale
      exact (affineTerm_pole_digit_dvd A M u src hm k e hk he).trans (dvd_mul_right _ _)
    have hScaled := affinePrefix_scaled src a.geometry.periods (affineDigitScale a)
      (affineWeightDenominator a.terms) m hm' hPhase hWeights hDigits linear deriv
    change F src = scale * ((List.range m).map fun k : ℕ =>
      if deriv then -(c / ((k : ℚ) + head.phase) ^ 2) else c / ((k : ℚ) + head.phase)).sum at hScaled
    have hHeadRead := affineFoldedHead_digit D M (A.specialize_covers hA T hT) hM hn hp hLarge
      i w σ j b deleted hNode hw hg r hr hR head hShift c hHead hAbove hRead
    have hKey : m = lownerArmDigitCount w head.label j ar.periods (i.floors[head.label]?.getD 0) := by
      simp only [m, hPeriods]
    refine ⟨src, hPick, hScaled.trans ?_⟩
    apply congrArg (scale * ·)
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, hKey]
    cases deriv
    · simpa only [Bool.false_eq_true, ite_false, affinePoleOrder, affinePoleWeight, V, N, c, r,
        Nat.add_comm] using hHeadRead.1
    · simpa only [ite_true, affinePoleOrder, affinePoleWeight, V, N, c, r,
        Nat.add_comm] using hHeadRead.2
  change (readAffineDigit linear deriv (affineWindowDigitAt a i w j) : ℚ) =
    scale * armAffineLeadingPrefix A M p n ((σ.val + p * j : ℕ) : ℤ) linear deriv
  rw [affineWindowDigitAt, read_window_fold]
  have hZero : readAffineDigit linear deriv AffineDigit.zero = 0 := by cases linear <;> cases deriv <;> rfl
  simp only [hZero, Int.cast_zero, zero_add]
  change (a.terms.map F).sum = _
  rw [hTerms, armDigit_filtered_sum _ pick F (fun t => scale * (∑ k ∈ N, V k t)) hS,
    List.sum_map_mul_left, armDigit_prefix_exchange A.collectedTerms N V]
  rfl

#print axioms affineWindowDigitAt_native

end CatalanCore.Uniform.Content.Generic.UR
