module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineLabelDivision
public import Mathlib.Data.Rat.Lemmas
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula

public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

private theorem affineFoldMax_ge_mem (hs : List LownerArmHead) (d : ℕ)
    {h : LownerArmHead} (hm : h ∈ hs) :
    h.shift.den ≤ hs.foldl (fun a k => max a k.shift.den) d := by
  have hseed (hs : List LownerArmHead) (b : ℕ) :
      b ≤ hs.foldl (fun a k => max a k.shift.den) b := by
    induction hs generalizing b with
    | nil => exact le_rfl
    | cons k ks ih => exact (le_max_left _ _).trans (ih _)
  induction hs generalizing d with
  | nil => simp at hm
  | cons k ks ih =>
    rcases List.mem_cons.mp hm with rfl | hx
    · exact (le_max_right _ _).trans (hseed _ _)
    · exact ih _ hx

theorem affineTerm_phase_bounds (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (t : AffineTerm) (ht : t ∈ (lownerAffineClass A M u).terms) :
    0 < t.phase ∧ t.phase ≤ 1 ∧
      t.phase.den ≤ (lownerAffineClass A M u).geometry.heads.foldl
        (fun q h => max q h.shift.den) 1 := by
  let hs : List LownerArmHead := A.shifts.zipIdx.map fun (s, i) =>
    ⟨i + 2, s, (lownerLambdaPoleIndex s u : ℚ) / s.den, M.moveOf s / (1 - M.suffix)⟩
  change t ∈ A.collectedTerms.filterMap (fun (s, _, c) =>
    (hs.find? fun h => h.shift == s).map fun h => (⟨h.label, h.phase, c⟩ : AffineTerm)) at ht
  obtain ⟨⟨s, _, c⟩, _, he⟩ := List.mem_filterMap.mp ht
  cases hFind : hs.find? (fun h => h.shift == s) with
  | none => simp [hFind] at he
  | some h =>
    have hmem : h ∈ hs := List.mem_of_find?_eq_some hFind
    have hMax := affineFoldMax_ge_mem hs 1 hmem
    simp only [hFind, Option.map_some, Option.some.injEq] at he
    subst t
    obtain ⟨⟨s', j⟩, _, rfl⟩ := List.mem_map.mp hmem
    let k := lownerLambdaPoleIndex s' u
    have hk := lownerLambdaPoleIndex_bounds s' u
    have hdQ : (0 : ℚ) < s'.den := Nat.cast_pos.mpr s'.den_pos
    change 0 < (k : ℚ) / s'.den ∧ (k : ℚ) / s'.den ≤ 1 ∧
      ((k : ℚ) / s'.den).den ≤ hs.foldl (fun q h => max q h.shift.den) 1
    refine ⟨div_pos (Nat.cast_pos.mpr hk.1) hdQ, (div_le_one hdQ).mpr (Nat.cast_le.mpr hk.2), ?_⟩
    have hd : ((k : ℚ) / s'.den).den ∣ s'.den := by
      apply Int.natCast_dvd_natCast.mp
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd (k : ℤ) (s'.den : ℤ)
    exact (Nat.le_of_dvd s'.den_pos hd).trans hMax

theorem affineTerm_pole_digit_dvd (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (t : AffineTerm) (ht : t ∈ (lownerAffineClass A M u).terms)
    (k r : ℕ) (hk : k < (lownerAffineClass A M u).geometry.periods) (hr : r = 1 ∨ r = 2) :
    (t.phase.den * k + t.phase.num.natAbs) ^ r ∣
      (affineLcmRange (((lownerAffineClass A M u).geometry.heads.foldl
        (fun q h => max q h.shift.den) 1) * (lownerAffineClass A M u).geometry.periods)) ^ 2 := by
  obtain ⟨hPos, hOne, hDen⟩ := affineTerm_phase_bounds A M u t ht
  simpa only [affineLcmRange, List.range_zero, List.foldl_nil, mul_one] using
    affinePoleFactor_pow_dvd t.phase hPos hOne _ _ 0 k r hDen hk hr

private theorem affineLcmRange_pos (b : ℕ) : 0 < affineLcmRange b := by
  have aux (xs : List ℕ) (d : ℕ) (hd : 0 < d) :
      0 < xs.foldl (fun c i => c.lcm (i + 1)) d := by
    induction xs generalizing d with
    | nil => exact hd
    | cons k ks ih => exact ih _ (Nat.lcm_pos hd (Nat.succ_pos k))
  exact aux (List.range b) 1 (by decide)

theorem affineDigitScale_pos (a : LownerAffineClass) : 0 < affineDigitScale a := by
  unfold affineDigitScale
  exact Nat.mul_pos (pow_pos (affineLcmRange_pos _) _) (affineLcmRange_pos _)

theorem affineWeightDenominator_pos (ts : List AffineTerm) : 0 < affineWeightDenominator ts := by
  have aux (xs : List AffineTerm) (d : ℕ) (hd : 0 < d) :
      0 < xs.foldl (fun c t => (c.lcm t.weight.1.den).lcm t.weight.2.den) d := by
    induction xs generalizing d with
    | nil => exact hd
    | cons t ts ih => exact ih _ (Nat.lcm_pos (Nat.lcm_pos hd t.weight.1.den_pos) t.weight.2.den_pos)
  exact aux ts 1 (by decide)

#print axioms affineTerm_pole_digit_dvd
#print axioms affineDigitScale_pos
#print axioms affineWeightDenominator_pos

end CatalanCore.Uniform.Content.Generic.UR
