module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BoundedProduct
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowNegativeBound
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowOneLimit

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology

theorem pole_vanish_of_norm_bound {f : ℂ → ℂ} {c : ℝ} {C : ℝ}
    (hb : ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖f z‖ ≤ C) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * f z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => z - (c : ℂ)) (𝓝 (c : ℂ)) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun z : ℂ => z - (c : ℂ)) (𝓝 (c : ℂ)) (𝓝 ((c : ℂ) - c)))
  apply tendsto_mul_zero_of_norm_bound (ht.mono_left inf_le_left)
  simp only [eventually_inf_principal]
  filter_upwards [hb] with z hz
  intro hi
  exact hz hi

theorem pole_vanish_of_half_bound {f : ℂ → ℂ} {c : ℝ} {C : ℝ}
    (hb : ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖f z‖ ≤ C * ‖z - (c : ℂ)‖ ^ (-1 / 2 : ℝ)) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * f z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun z : ℂ => C * Real.sqrt ‖z - (c : ℂ)‖)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => C * Real.sqrt ‖z - (c : ℂ)‖) := by fun_prop
    simpa using (hc.tendsto (c : ℂ)).mono_left inf_le_left
  apply squeeze_zero' (Eventually.of_forall (fun z => norm_nonneg _)) _ ht
  simp only [eventually_inf_principal]
  filter_upwards [hb] with z hz
  intro hi
  have hn : 0 < ‖z - (c : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro heq
    apply hi
    have hh := congrArg Complex.im heq
    simpa using hh
  have hs : Real.sqrt ‖z - (c : ℂ)‖ ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (hz hi) (norm_nonneg _)).trans_eq
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
  field_simp [hs]
  linear_combination -C * Real.sq_sqrt (norm_nonneg (z - (c : ℂ)))

theorem rowCauchy_endpoint_pole_vanish {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {c : ℝ}
    (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * rowCauchy p t k e z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  rcases hc with rfl | rfl | rfl
  · obtain ⟨C, hC⟩ := rowCauchy_negative_endpoint_bound hp t k e he he'
    apply pole_vanish_of_half_bound (C := C)
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] using hC
  · have hf := (analyticAt_rowCauchy_real hp t k e he he' (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto
    have ht := (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun z : ℂ => z - 0) (𝓝 0) (𝓝 ((0 : ℂ) - 0)))
    simpa only [Complex.ofReal_zero, sub_zero, zero_mul, id_eq] using (ht.mul hf).mono_left inf_le_left
  · have hf := tendsto_rowCauchy_one hp t k e he he'
    have ht : Tendsto (fun z : ℂ => z - 1) (𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
      have hh : Continuous (fun z : ℂ => z - 1) := by fun_prop
      simpa using (hh.tendsto (1 : ℂ)).mono_left inf_le_left
    simpa only [Complex.ofReal_one, zero_mul] using ht.mul hf

#print axioms rowCauchy_endpoint_pole_vanish

end CatalanCore.Uniform.Decay.Machine.RH.Beta
