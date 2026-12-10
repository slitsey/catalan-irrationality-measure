module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Column
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowMoments

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Complex

noncomputable def pairingIntegrand (f : ℝ → ℂ) (ψ : ℝ → ℝ) (B Q : ℕ) (z s : ℝ) : ℂ :=
  f z * (s ^ B * (1 - s) ^ (Q + 1) : ℝ) * ((ψ z : ℂ) - (s : ℂ))⁻¹

theorem norm_pairingIntegrand_le {f : ℝ → ℂ} {ψ : ℝ → ℝ} (B Q : ℕ)
    {z s : ℝ} (hz : 1 ≤ |ψ z|) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖pairingIntegrand f ψ B Q z s‖ ≤ ‖f z‖ * (s ^ B * (1 - s) ^ Q) := by
  by_cases hs1 : s = 1
  · subst s
    simpa [pairingIntegrand] using
      (mul_nonneg (norm_nonneg (f z)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 0) Q))
  have hs0 : 0 ≤ s := hs.1
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
  have hδ : 0 < 1 - s := sub_pos.mpr hslt
  have hρ : 0 ≤ s ^ B * (1 - s) ^ (Q + 1) :=
    mul_nonneg (pow_nonneg hs0 _) (pow_nonneg hδ.le _)
  have hden : 1 - s ≤ ‖(ψ z : ℂ) - (s : ℂ)‖ := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    have ht : |ψ z| ≤ |ψ z - s| + s := by
      calc
        |ψ z| = |(ψ z - s) + s| := by congr 1; ring
        _ ≤ |ψ z - s| + |s| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg hs0]
    linarith
  unfold pairingIntegrand
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hρ, norm_inv]
  calc
    _ ≤ (‖f z‖ * (s ^ B * (1 - s) ^ (Q + 1))) * (1 - s)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hδ hden) (mul_nonneg (norm_nonneg _) hρ)
    _ = _ := by rw [pow_succ]; field_simp [(sub_pos.mpr hslt).ne'] <;> ring

theorem integrable_pairingIntegrand {f : ℝ → ℂ} {ψ : ℝ → ℝ}
    (hm : Measurable f) (hψ : Measurable ψ) (hf : Integrable f)
    (hsource : ∀ᵐ z : ℝ, 1 ≤ |ψ z|) (B Q : ℕ) :
    Integrable (fun v : ℝ × ℝ => pairingIntegrand f ψ B Q v.1 v.2)
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hF : Measurable (fun v : ℝ × ℝ => pairingIntegrand f ψ B Q v.1 v.2) := by
    unfold pairingIntegrand
    fun_prop
  have hG : Measurable (fun v : ℝ × ℝ => ‖f v.1‖ * (v.2 ^ B * (1 - v.2) ^ Q)) := by fun_prop
  have hβ : Integrable (fun s : ℝ => s ^ B * (1 - s) ^ Q)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    exact (by fun_prop : Continuous (fun s : ℝ => s ^ B * (1 - s) ^ Q)).continuousOn.integrableOn_Icc
  apply (hf.norm.mul_prod hβ).mono' hF.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hF.norm hG)).mpr
  filter_upwards [hsource] with z hz
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact norm_pairingIntegrand_le B Q hz hs

theorem tau_mul_tt {z : ℝ} (hz : z ≠ 0) : tau z * tt z = 1 := by
  unfold tau tt
  field_simp
  ring

theorem rowDensity_step (e : ℤ) {C : ℕ} (hC : 2 ≤ C) (h : ℕ) (z : ℝ) :
    rowDensity e C h z * tt z = rowDensity e (C + 1) h z := by
  unfold rowDensity
  rw [show C + 1 - 2 = (C - 2) + 1 by omega, pow_succ]
  ring

theorem rowDensity_kernel (e : ℤ) {C : ℕ} (hC : 2 ≤ C) (h : ℕ) (z s : ℝ) :
    rowDensity e C h z / (tau z - s) = rowDensity e (C + 1) h z / (1 - tt z * s) := by
  by_cases hz : z = 0
  · subst z
    simp [rowDensity, tau, tt]
  have ht : tt z ≠ 0 := by
    unfold tt
    exact div_ne_zero (mul_ne_zero (by norm_num) hz) (ne_of_gt (by positivity : 0 < 1 + z ^ 2))
  have heq : tau z - s = (1 - tt z * s) / tt z := by
    apply (eq_div_iff ht).mpr
    have hh := tau_mul_tt hz
    nlinarith
  calc
    _ = rowDensity e C h z * (tt z / (1 - tt z * s)) := by rw [heq, div_eq_mul_inv, inv_div]
    _ = (rowDensity e C h z * tt z) / (1 - tt z * s) := by ring
    _ = _ := by rw [rowDensity_step e hC h z]

theorem integrable_rowPairing {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    Integrable (fun v : ℝ × ℝ => pairingIntegrand (rowMass p t k e) tau
      (p.b.toNat + c) (p.q.toNat - 1) v.1 v.2)
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
  integrable_pairingIntegrand (measurable_rowMass p t k e) (by unfold tau; fun_prop)
    (integrable_rowMass hp t k e he he') ae_tau_abs_ge_one _ _

#print axioms integrable_rowPairing

end CatalanCore.Uniform.Decay.Machine.RH.Beta
