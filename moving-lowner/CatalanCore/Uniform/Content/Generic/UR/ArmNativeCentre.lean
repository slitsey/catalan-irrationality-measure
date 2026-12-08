module

public import CatalanCore.Uniform.Content.Generic.UR.ArmNativePolar
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPrefix

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

section

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}

/-- The normalization of the native recentering uses the derivative prefixes
between the rational starting coset and the translated starting argument. -/
theorem armNative_centre_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {p n e : ℕ} (hpv : PAdicVal v p) {P X : K} (hP : v P = 1) (hX : 0 ≤ v X)
    (hCoeff : ∀ t ∈ D.collectedTerms, ¬ p ∣ t.2.2.den)
    (hLocal : ∀ t ∈ D.collectedTerms, ∀ j < armModeMoveAt M n t.1, ∃ W : ℕ,
      ((j : K) + (t.1 : K) = 0 ∨ v ((j : K) + (t.1 : K)) ≤ (W : ℕ)) ∧
        (t.2.1 + 1) * W ≤ e) :
    0 ≤ v (P ^ e * (X - (armModeOffsetAt D M n : K))) := by
  have hpow : v (P ^ e) = (e : WithTop ℤ) := by
    rw [AddValuation.map_pow, hP, nsmul_one]
  have hX' : 0 ≤ v (P ^ e * X) := by
    rw [AddValuation.map_mul, hpow]
    exact add_nonneg (by positivity) hX
  rw [mul_sub]
  refine v.map_le_sub hX' ?_
  · change 0 ≤ v (P ^ e * (algebraMap ℚ K (armModeOffsetAt D M n)))
    unfold armModeOffsetAt
    simp only [map_list_sum, List.map_map]
    rw [← List.sum_map_mul_left]
    apply v_list_sum_nonneg
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    rcases a with ⟨s, order, coeff⟩
    simp only [Function.comp_apply, map_mul, map_list_sum, List.map_map, map_inv₀,
      map_pow, map_add, map_natCast, map_ratCast]
    rw [← mul_assoc, ← List.sum_map_mul_left]
    apply v_list_sum_nonneg
    intro a ha'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha'
    change j ∈ (List.range (armModeMoveAt M n s)).flatMap (fun k : ℕ => [(k : ℚ)]) at hj
    obtain ⟨k, hk, hjk⟩ := List.mem_flatMap.mp hj
    have hkj : j = (k : ℚ) := List.mem_singleton.mp hjk
    rw [hkj]
    obtain ⟨W, hshift, hdepth⟩ := hLocal (s, order, coeff) ha k (List.mem_range.mp hk)
    simp only [Function.comp_apply]
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hpow]
    have hcoeff := add_nonneg (hpv.nat_nonneg order)
      (lownerRatIntegral hpv coeff (hCoeff (s, order, coeff) ha))
    have hinv := HOL.v_inv_pow_ge (W := W) hshift (order + 1)
    simpa only [eq_ratCast, map_inv₀, map_pow, map_add, map_natCast, Rat.cast_natCast,
      add_comm (s : K) (k : K), add_assoc] using
      (HOL.nonneg_of_parts hcoeff hinv hdepth)

end

#print axioms armNative_centre_integral

end CatalanCore.Uniform.Content.Generic.UR
