module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Transforms
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Moments

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology Complex

theorem norm_cauchyAlong_le_of_separation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hf : Integrable f μ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᵐ a ∂μ, δ ≤ ‖ψ a - z‖) :
    ‖cauchyAlong μ ψ f z‖ ≤ (∫ a, ‖f a‖ ∂μ) / δ := by
  unfold cauchyAlong
  calc
    ‖∫ a, f a * (ψ a - z)⁻¹ ∂μ‖ ≤ ∫ a, ‖f a‖ / δ ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.div_const δ)
      filter_upwards [hd] with a ha
      rw [norm_mul, norm_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ ha) (norm_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, integral_mul_const]

theorem norm_rowCauchy_real_le {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ‖rowCauchy p t k e (s : ℂ)‖ ≤ (∫ z, ‖rowMass p t k e z‖) / (1 - s) := by
  have hd : ∀ᵐ z : ℝ, 1 - s ≤ ‖(tau z : ℂ) - (s : ℂ)‖ := by
    filter_upwards [ae_tau_abs_ge_one] with z hz
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    have ht : |tau z| ≤ |tau z - s| + s := by
      calc
        |tau z| = |(tau z - s) + s| := by congr 1; ring
        _ ≤ |tau z - s| + |s| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg hs.1]
    linarith
  exact norm_cauchyAlong_le_of_separation (integrable_rowMass hp t k e he he') (sub_pos.mpr hs.2) hd

theorem measurable_rowMass (p : Tuple) (t k : ℂ) (e : ℤ) : Measurable (rowMass p t k e) := by
  have hw : Measurable (weight t k) := by
    unfold weight
    exact Measurable.piecewise measurableSet_Iio measurable_const
      (Measurable.piecewise measurableSet_Iio measurable_const measurable_const)
  unfold rowMass
  apply hw.mul
  unfold rowDensity tt
  fun_prop

theorem stronglyMeasurable_rowCauchy (p : Tuple) (t k : ℂ) (e : ℤ) :
    StronglyMeasurable (rowCauchy p t k e) := by
  have hm : Measurable (fun v : ℂ × ℝ => rowMass p t k e v.2 * ((tau v.2 : ℂ) - v.1)⁻¹) :=
    ((measurable_rowMass p t k e).comp measurable_snd).mul
      (((measurable_tau.comp measurable_snd).sub measurable_fst).inv)
  exact hm.stronglyMeasurable.integral_prod_right'

noncomputable def columnDensity (p : Tuple) (t k : ℂ) (e : ℤ) (s : ℝ) : ℂ :=
  rowCauchy p t k e (s : ℂ) * (s ^ p.b.toNat * (1 - s) ^ p.q.toNat : ℝ)

theorem integrable_columnDensity {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Integrable (columnDensity p t k e) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hp' := hp
  rcases hp' with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  have hQN : (p.q.toNat : ℤ) = p.q := Int.toNat_of_nonneg (by omega)
  have hQ : 1 ≤ p.q.toNat := by omega
  let M : ℝ := ∫ z, ‖rowMass p t k e z‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hm : AEStronglyMeasurable (columnDensity p t k e) (volume.restrict (Icc (0 : ℝ) 1)) := by
    unfold columnDensity
    exact ((stronglyMeasurable_rowCauchy p t k e).comp_measurable measurable_ofReal).aestronglyMeasurable.mul
      (by fun_prop)
  apply (integrable_const M).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  by_cases hs1 : s = 1
  · subst s
    simpa [columnDensity, zero_pow (by omega : p.q.toNat ≠ 0)] using hM
  have hs0 : 0 ≤ s := hs.1
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1s1 : 1 - s ≤ 1 := by linarith
  have hρ0 : 0 ≤ s ^ p.b.toNat * (1 - s) ^ p.q.toNat :=
    mul_nonneg (pow_nonneg hs0 _) (pow_nonneg h1s _)
  have hqpow : (1 - s) ^ p.q.toNat ≤ 1 - s := by
    calc
      _ = (1 - s) ^ (p.q.toNat - 1) * (1 - s) := by rw [← pow_succ]; congr 1; omega
      _ ≤ 1 * (1 - s) := mul_le_mul_of_nonneg_right (pow_le_one₀ h1s h1s1) h1s
      _ = _ := one_mul _
  have hρ : s ^ p.b.toNat * (1 - s) ^ p.q.toNat ≤ 1 - s := by
    calc
      _ ≤ 1 * (1 - s) ^ p.q.toNat := mul_le_mul_of_nonneg_right
        (pow_le_one₀ hs0 hs.2) (pow_nonneg h1s _)
      _ ≤ _ := by simpa only [one_mul] using hqpow
  change ‖rowCauchy p t k e (s : ℂ) * (s ^ p.b.toNat * (1 - s) ^ p.q.toNat : ℝ)‖ ≤ M
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
  calc
    _ ≤ (M / (1 - s)) * (1 - s) := mul_le_mul
      (norm_rowCauchy_real_le hp t k e he he' ⟨hs0, hslt⟩) hρ hρ0
      (div_nonneg hM (sub_pos.mpr hslt).le)
    _ = M := div_mul_cancel₀ _ (sub_pos.mpr hslt).ne'

#print axioms integrable_columnDensity

end CatalanCore.Uniform.Decay.Machine.RH.Beta
