module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineLabelDivision
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula

public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- In the interior, all retained labels are below the exact range
used by the digit scale. -/
theorem affine_counted_upper_le_scale_range (A : TranslatedArmAffineDesign)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hM : M.Covers (A.specialize T).shifts)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (hRead : ArmClassCutRead (lownerArmClass (A.specialize T) M u) x i)
    (hAbove : (lownerArmClass (A.specialize T) M u).lowerEnd < x) :
    let g := (lownerAffineClass A M u).geometry
    (armCountedWindowBounds i w).upper ≤ ⌈g.upper / g.lowerEnd⌉₊ := by
  dsimp only
  let D := A.specialize T
  let ar := lownerArmClass D M u
  let g := (lownerAffineClass A M u).geometry
  let src : LownerCutSource := ⟨1, 0, ar.upper⟩
  have hs : src ∈ ar.cuts := by simp [src, LownerArmClass.cuts]
  have hf := armClass_cutFloor D M u src hs x
  rw [← hRead.floors] at hf
  change i.floors[1]? = some ⌊(0 : ℚ) + ar.upper / x⌋ at hf
  have hG : g.upper = ar.upper ∧ g.lowerEnd = ar.lowerEnd := by
    unfold g ar lownerAffineClass lownerArmClass
    rw [A.specialize_shifts T hT]
    exact ⟨rfl,rfl⟩
  have hUpper : 0 < ar.upper := by
    have hS := armModeRankSuffix_pos M hM
    have hEq : ar.upper = 1 + 2 * armModeRankSuffix M := by
      unfold ar LownerArmClass.upper lownerArmClass
      rfl
    rw [hEq]
    positivity
  have hL : 0 < ar.lowerEnd := (armModeClass_domain D M u hM).1
  have hLess : ar.upper / x < g.upper / g.lowerEnd := by
    rw [hG.1,hG.2]
    exact div_lt_div_of_pos_left hUpper hL hAbove
  have hcast : ar.upper / x < ((⌈g.upper / g.lowerEnd⌉₊ : ℕ) : ℚ) :=
    hLess.trans_le (Nat.le_ceil _)
  have hI : ⌊ar.upper / x⌋ < (⌈g.upper / g.lowerEnd⌉₊ : ℕ) :=
    Int.floor_lt.mpr (by exact_mod_cast hcast)
  simp only [zero_add] at hf
  change (armCountedWindowBounds i w).upper ≤ ⌈g.upper / g.lowerEnd⌉₊
  simp only [armCountedWindowBounds, lownerWindowLabelBounds, lownerWindowLabelBound, hf, Option.getD_some]
  split <;> omega

/-- For actual labels the raw coefficient difference is divisible by the
signed physical period gap. -/
theorem affineRawWindow_gap (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j k : ℕ) (hNe : j ≠ k)
    (hJ : j < (armCountedWindowBounds i w).upper) (hK : k < (armCountedWindowBounds i w).upper)
    (hUpper : (armCountedWindowBounds i w).upper ≤ ⌈a.geometry.upper / a.geometry.lowerEnd⌉₊)
    (hPole : ∀ t ∈ a.terms, ∀ l < a.geometry.periods,
      t.phase.den * l + t.phase.num.natAbs ∣
        (affineLcmRange ((a.geometry.heads.foldl (fun q h => max q h.shift.den) 1) * a.geometry.periods)) ^ 2)
    (linear : Bool) :
    let v := subCoeffs (affineRawWindowDigit a i w k).value (affineRawWindowDigit a i w j).value
    ((k : ℤ) - (j : ℤ)) ∣ if linear then v.2 else v.1 := by
  let d := affineDigitScale a
  let dh := affineWeightDenominator a.terms
  let b := ⌈a.geometry.upper / a.geometry.lowerEnd⌉₊
  let base := (affineLcmRange ((a.geometry.heads.foldl (fun q h => max q h.shift.den) 1) *
    a.geometry.periods)) ^ 2
  have hAbs : ((k : ℤ) - (j : ℤ)).natAbs ≤ b := by
    have hInt : (((k : ℤ) - (j : ℤ)).natAbs : ℤ) ≤ (b : ℤ) := by
      rw [Int.natCast_natAbs, abs_le]
      dsimp only [b]
      omega
    exact_mod_cast hInt
  let ofs := a.terms.map fun t =>
    (if w.cutBelow t.label then (1 : ℤ) else 0) - i.floors[t.label]?.getD 0
  let S (r : ℕ) := ((a.terms.map (affinePrefix a.geometry.periods d dh)).zip ofs).foldl
    (fun total (digitsAt, offset) =>
      total.plus (digitsAt[min a.geometry.periods ((r : ℤ) + offset).toNat]?.getD AffineDigit.zero))
    AffineDigit.zero
  have hS (r : ℕ) : S r = affineWindowDigitAt a i w r :=
    affine_zip_fold a i w r a.terms AffineDigit.zero
  have h := affineWindow_value_gap_dvd a.terms ofs a.geometry.periods d base b dh j k rfl
    hPole hNe hAbs linear
  change ((k : ℤ) - (j : ℤ)) ∣ affineValueCoeff linear (S k) - affineValueCoeff linear (S j) at h
  rw [hS, hS] at h
  simp only [affineRawWindowDigit, hJ, hK, ite_true]
  cases linear <;> exact h

#print axioms affine_counted_upper_le_scale_range
#print axioms affineRawWindow_gap

end CatalanCore.Uniform.Content.Generic.UR
