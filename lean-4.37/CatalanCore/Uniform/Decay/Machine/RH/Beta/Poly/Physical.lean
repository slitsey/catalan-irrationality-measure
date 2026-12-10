module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Unfold
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Folding
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Entry
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.Integrability

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter CatalanMeasure.Parametric

/-- At the physical multipliers the entry is exactly the existing real entry. -/
theorem physical_entry_eq {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j)
    (r c : ℕ) (hr : r < P.n j) :
    entry (nominal P j) 1 (-5) r c = (realEntry P j r c : ℂ) := by
  let p := nominal P j
  let g : ℝ → ℝ := fun x => (weight 1 (-5) x).re * integrand p r c x
  have hf := integrable_poly_weight_mul (integrable_nominal_integrand hP hj r c hr) 1 (-5)
  have hg : Integrable g := by
    have hh := Complex.reCLM.integrable_comp hf
    change Integrable (fun x : ℝ => (weight 1 (-5) x * (integrand (nominal P j) r c x : ℂ)).re) at hh
    simpa only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hh
  have hn := CatalanMeasure.Parametric.n_pos hP hj
  have hC : 1 ≤ P.C j := by unfold Parameters.C Parameters.L; omega
  have heC : (P.C j : ℤ) - 1 = ((P.C j - 1 : ℕ) : ℤ) := by omega
  have hsheets : (∫ x in Ioo (-1 : ℝ) 1, g x + g x⁻¹ / x ^ 2) = realEntry P j r c := by
    rw [realEntry_coordinate hP hj hr c]
    apply integral_congr_ae
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with x hx hx0
    change (weight 1 (-5) x).re * integrand p r c x +
      ((weight 1 (-5) x⁻¹).re * integrand p r c x⁻¹) / x ^ 2 = _
    rw [mul_div_assoc, integrand_inv p r c x hx0]
    simp only [integrand, p, nominal, heC, ← Nat.cast_add, zpow_natCast, rowOffset]
    by_cases hxneg : x < 0
    · have hinvneg : x⁻¹ < 0 := inv_lt_zero.mpr hxneg
      norm_num [weight, hxneg, hinvneg]
      ring
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
      have hinvpos : 0 < x⁻¹ := inv_pos.mpr hxpos
      have hinvgt : 1 < x⁻¹ := (one_lt_inv₀ hxpos).mpr hx.2
      norm_num [weight, hxneg, hx.2, not_lt.mpr hinvpos.le, not_lt.mpr hinvgt.le]
      ring
  have hreal : (∫ x : ℝ, g x) = realEntry P j r c :=
    (integral_fold_inverse g hg).trans hsheets
  have hcast (x : ℝ) : (g x : ℂ) = weight 1 (-5) x * (integrand p r c x : ℂ) := by
    have hi : (weight 1 (-5) x).im = 0 := by
      unfold weight
      split_ifs <;> norm_num
    apply Complex.ext <;> simp [g, Complex.mul_re, Complex.mul_im, hi]
  calc
    entry p 1 (-5) r c = ∫ x : ℝ, (g x : ℂ) := by
      unfold entry
      exact integral_congr_ae (Eventually.of_forall (fun x => (hcast x).symm))
    _ = Complex.ofReal (∫ x : ℝ, g x) := Complex.ofRealCLM.integral_comp_comm hg
    _ = _ := congrArg Complex.ofReal hreal

end CatalanCore.Uniform.Decay.Machine.RH.Beta


