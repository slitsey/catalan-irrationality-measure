module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.CoordinateBound
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Poly.KernelBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

/-- Absolute convergence of the natural-power form of the bimoment integrand. -/
theorem integrable_natural_integrand (e : ℤ) (a h b q : ℕ) (hh : 1 ≤ h)
    (he0 : -(a : ℤ) ≤ e) (he1 : e ≤ a) :
    Integrable (fun z : ℝ =>
      z ^ e * ((1 - tt z) ^ h * (tt z) ^ a * (4 * |z| / (1 + z ^ 2) ^ 2)) *
        ∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ q / (1 - tt z * s)) := by
  have htt : Measurable tt := by unfold tt; fun_prop
  have hi := (measurable_inner_moment b q).comp htt
  have hm : Measurable (fun z : ℝ =>
      z ^ e * ((1 - tt z) ^ h * (tt z) ^ a * (4 * |z| / (1 + z ^ 2) ^ 2)) *
        ∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ q / (1 - tt z * s)) := by
    fun_prop
  apply (integrable_coordinate_jacobian.const_mul ((2 : ℝ) ^ a * 2 ^ h)).mono' hm.aestronglyMeasurable
  have hne : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with z hz
  have hc := coordinate_monomial_bound z hz a e he0 he1
  have hk := inner_moment_bound b q h hh (tt z) (tt_mem z).1 (tt_mem z).2
  have hjac : 0 ≤ 4 * |z| / (1 + z ^ 2) ^ 2 := by positivity
  have he : z ^ e * ((1 - tt z) ^ h * (tt z) ^ a * (4 * |z| / (1 + z ^ 2) ^ 2)) *
      (∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ q / (1 - tt z * s)) =
      (z ^ e * (tt z) ^ a) * (4 * |z| / (1 + z ^ 2) ^ 2) *
        ((1 - tt z) ^ h * (∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ q / (1 - tt z * s))) := by ring
  rw [he, norm_mul, norm_mul, Real.norm_of_nonneg hjac]
  calc
    _ ≤ ((2 : ℝ) ^ a * (4 * |z| / (1 + z ^ 2) ^ 2)) * (2 : ℝ) ^ h :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc hjac) hk (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Absolute convergence at every positive nominal size. -/
theorem integrable_nominal_integrand {P : CatalanMeasure.Parametric.Parameters}
    (hP : CatalanMeasure.Parametric.Admissible P) {j : ℕ} (hj : 0 < j)
    (r c : ℕ) (hr : r < P.n j) :
    Integrable (fun z : ℝ => (integrand (nominal P j) r c z : ℂ)) := by
  have hn := CatalanMeasure.Parametric.n_pos hP hj
  have hh : 1 ≤ P.h j := by
    exact Nat.succ_le_of_lt (Nat.mul_pos hP.2.2.2.1 hj)
  have hC : 1 ≤ P.C j := by
    unfold CatalanMeasure.Parametric.Parameters.C CatalanMeasure.Parametric.Parameters.L
    omega
  have heC : (P.C j : ℤ) - 1 = ((P.C j - 1 : ℕ) : ℤ) := by omega
  have he0 : -((P.C j - 1 : ℕ) : ℤ) ≤ (r : ℤ) - P.g j := by
    unfold CatalanMeasure.Parametric.Parameters.C CatalanMeasure.Parametric.Parameters.L at *
    omega
  have he1 : (r : ℤ) - P.g j ≤ ((P.C j - 1 : ℕ) : ℤ) := by
    unfold CatalanMeasure.Parametric.Parameters.C CatalanMeasure.Parametric.Parameters.L at *
    omega
  have hf := integrable_natural_integrand ((r : ℤ) - P.g j) (P.C j - 1) (P.h j)
    (P.b j + c) (P.q j) hh he0 he1
  have he : (fun z : ℝ => integrand (nominal P j) r c z) =
      (fun z : ℝ => z ^ ((r : ℤ) - P.g j) *
        ((1 - tt z) ^ P.h j * (tt z) ^ (P.C j - 1) * (4 * |z| / (1 + z ^ 2) ^ 2)) *
        ∫ s in (0 : ℝ)..1, s ^ (P.b j + c) * (1 - s) ^ P.q j / (1 - tt z * s)) := by
    funext z
    simp only [integrand, nominal, heC, ← Nat.cast_add, zpow_natCast]
  have hreal : Integrable (fun z : ℝ => integrand (nominal P j) r c z) := by rwa [he]
  exact Complex.ofRealCLM.integrable_comp hreal

end CatalanCore.Uniform.Decay.Machine.RH.Beta
