module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Inversion

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter

/-- Fold the two reciprocal sheets into the interval between minus one and one. -/
theorem integral_fold_inverse (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ x : ℝ, g x) =
      ∫ x in Ioo (-1 : ℝ) 1, g x + g x⁻¹ / x ^ 2 := by
  let S := Ioo (-1 : ℝ) 1
  have hs : MeasurableSet S := measurableSet_Ioo
  let v := Sᶜ.indicator g
  have hv : Integrable v := hg.indicator hs.compl
  have hne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by rw [ae_iff]; simp
  have htrans : (fun x : ℝ => v x⁻¹ / x ^ 2) =ᵐ[volume]
      S.indicator (fun x : ℝ => g x⁻¹ / x ^ 2) := by
    filter_upwards [hne 0, hne 1, hne (-1)] with x hx0 hx1 hxm1
    have habs : |x| ≠ 1 := by
      intro hh
      have hh' : |x| = |(1 : ℝ)| := by simpa using hh
      rcases abs_eq_abs.mp hh' with hh | hh
      · exact hx1 hh
      · exact hxm1 hh
    have hS : x ∈ S ↔ |x| < 1 := by simp [S, abs_lt]
    have hInv : x⁻¹ ∈ S ↔ 1 < |x| := by
      change (-1 < x⁻¹ ∧ x⁻¹ < 1) ↔ 1 < |x|
      rw [← abs_lt, abs_inv]
      exact inv_lt_one₀ (abs_pos.mpr hx0)
    by_cases hxS : x ∈ S
    · have hiS : x⁻¹ ∉ S := by
        rw [hInv]
        have := hS.mp hxS
        linarith
      simp [v, hxS, hiS]
    · have hiS : x⁻¹ ∈ S := by
        rw [hInv]
        have hh : 1 ≤ |x| := le_of_not_gt (fun hh => hxS (hS.mpr hh))
        exact lt_of_le_of_ne hh (Ne.symm habs)
      simp [v, hxS, hiS]
  have hi : IntegrableOn (fun x : ℝ => g x⁻¹ / x ^ 2) S := by
    apply (integrable_indicator_iff hs).mp
    exact ((inv_change_variables v).2.mp hv).congr htrans
  have hout : (∫ x in Sᶜ, g x) = ∫ x in S, g x⁻¹ / x ^ 2 := by
    calc
      (∫ x in Sᶜ, g x) = ∫ x, v x := (integral_indicator hs.compl).symm
      _ = ∫ x, v x⁻¹ / x ^ 2 := (inv_change_variables v).1
      _ = ∫ x, S.indicator (fun x : ℝ => g x⁻¹ / x ^ 2) x := integral_congr_ae htrans
      _ = _ := integral_indicator hs
  calc
    (∫ x : ℝ, g x) = (∫ x in S, g x) + ∫ x in Sᶜ, g x := (integral_add_compl hs hg).symm
    _ = (∫ x in S, g x) + ∫ x in S, g x⁻¹ / x ^ 2 := by rw [hout]
    _ = _ := (integral_add hg.integrableOn hi).symm

end CatalanCore.Uniform.Decay.Machine.RH.Beta
