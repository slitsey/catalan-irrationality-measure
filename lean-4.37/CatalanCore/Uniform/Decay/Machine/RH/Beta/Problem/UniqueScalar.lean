module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueJump
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PoleRemoval
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BoundedProduct
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootRatios

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric

theorem IsRow.first_pair_bound {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖v z 0‖ ≤ C ∧ ‖v z 1‖ ≤ C := by
  rcases hc with rfl | rfl | rfl
  · obtain ⟨C, hC⟩ := hv.neg_one
    refine ⟨C, ?_⟩
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    filter_upwards [hC] with z hz
    intro hi
    exact ⟨(hz hi).1, (hz hi).2.1⟩
  · obtain ⟨C, hC⟩ := hv.zero
    refine ⟨C, ?_⟩
    simp only [Complex.ofReal_zero]
    filter_upwards [hC] with z hz
    intro hi
    exact ⟨(norm_le_pi_norm (v z) 0).trans (hz hi), (norm_le_pi_norm (v z) 1).trans (hz hi)⟩
  · obtain ⟨C, hC⟩ := hv.one
    refine ⟨C, ?_⟩
    simp only [Complex.ofReal_one]
    filter_upwards [hC] with z hz
    intro hi
    exact ⟨(norm_le_pi_norm (v z) 0).trans (hz hi), (norm_le_pi_norm (v z) 1).trans (hz hi)⟩

theorem IsRow.first_sum_pole_vanish {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * (v z 0 + v z 1))
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hv.first_pair_bound hc
  have ht : Tendsto (fun z : ℂ => z - (c : ℂ)) (𝓝 (c : ℂ)) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun z : ℂ => z - (c : ℂ)) (𝓝 (c : ℂ)) (𝓝 ((c : ℂ) - c)))
  apply tendsto_mul_zero_of_norm_bound (ht.mono_left inf_le_left) (C := 2 * C)
  simp only [eventually_inf_principal]
  filter_upwards [hC] with z hz
  intro hi
  exact (norm_add_le _ _).trans (by linarith [(hz hi).1, (hz hi).2])

theorem IsRow.first_difference_pole_vanish {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * ((v z 0 - v z 1) / sq z))
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hv.first_pair_bound hc
  have hb : ∀ᶠ z : ℂ in (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), ‖v z 0 - v z 1‖ ≤ 2 * C := by
    simp only [eventually_inf_principal]
    filter_upwards [hC] with z hz
    intro hi
    exact (norm_sub_le _ _).trans (by linarith [(hz hi).1, (hz hi).2])
  have ht := tendsto_mul_zero_of_norm_bound (tendsto_endpoint_div_sq hc) hb
  convert ht using 1
  funext z
  ring

theorem endpoint_ball_regular {c x : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1)
    (hx : |x - c| < (1 / 2 : ℝ)) (hxc : x ≠ c) : x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
  have hn : x ≠ -1 := by
    intro he; subst x
    rcases hc with rfl | rfl | rfl <;> norm_num at hx <;> norm_num at hxc
  have h0 : x ≠ 0 := by
    intro he; subst x
    rcases hc with rfl | rfl | rfl <;> norm_num at hx <;> norm_num at hxc
  have h1 : x ≠ 1 := by
    intro he; subst x
    rcases hc with rfl | rfl | rfl <;> norm_num at hx <;> norm_num at hxc
  exact ⟨hn, h0, h1⟩

theorem IsRow.first_sum_holo {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) : DifferentiableOn ℂ (fun z => v z 0 + v z 1) {z | z.im ≠ 0} :=
  ((differentiableOn_pi.mp hv.holo) 0).add ((differentiableOn_pi.mp hv.holo) 1)

theorem IsRow.first_difference_holo {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) : DifferentiableOn ℂ (fun z => (v z 0 - v z 1) / sq z) {z | z.im ≠ 0} :=
  (((differentiableOn_pi.mp hv.holo) 0).sub ((differentiableOn_pi.mp hv.holo) 1)).div
    differentiableOn_sq (fun z hz => sq_ne_zero_offReal hz)

theorem IsRow.first_sum_endpoint_germ {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c : ℂ) ∧
      ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → v z 0 + v z 1 = F z := by
  apply analytic_germ_of_offReal_pole_vanish hv.first_sum_holo isOpen_ball
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) _ (hv.first_sum_pole_vanish hc)
  intro x hx hxc
  have hx' : |x - c| < (1 / 2 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx
  obtain ⟨hn, h0, h1⟩ := endpoint_ball_regular hc hx' hxc
  exact hv.first_sum_germ hn h0 h1

theorem IsRow.first_difference_endpoint_germ {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c : ℂ) ∧
      ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → (v z 0 - v z 1) / sq z = F z := by
  apply analytic_germ_of_offReal_pole_vanish hv.first_difference_holo isOpen_ball
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) _ (hv.first_difference_pole_vanish hc)
  intro x hx hxc
  have hx' : |x - c| < (1 / 2 : ℝ) := by
    simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx
  obtain ⟨hn, h0, h1⟩ := endpoint_ball_regular hc hx' hxc
  exact hv.first_difference_germ hn h0 h1

theorem IsRow.first_sum_extension_differentiable {p : Tuple} {t k : ℂ}
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v) :
    Differentiable ℂ (extendFrom {z : ℂ | z.im ≠ 0} (fun z => v z 0 + v z 1)) := by
  apply differentiableOn_univ.mp
  apply differentiableOn_offReal_extension hv.first_sum_holo isOpen_univ
  intro x _
  by_cases hn : x = -1
  · exact hv.first_sum_endpoint_germ (Or.inl hn)
  by_cases h0 : x = 0
  · exact hv.first_sum_endpoint_germ (Or.inr (Or.inl h0))
  by_cases h1 : x = 1
  · exact hv.first_sum_endpoint_germ (Or.inr (Or.inr h1))
  exact hv.first_sum_germ hn h0 h1

theorem IsRow.first_difference_extension_differentiable {p : Tuple} {t k : ℂ}
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v) :
    Differentiable ℂ (extendFrom {z : ℂ | z.im ≠ 0} (fun z => (v z 0 - v z 1) / sq z)) := by
  apply differentiableOn_univ.mp
  apply differentiableOn_offReal_extension hv.first_difference_holo isOpen_univ
  intro x _
  by_cases hn : x = -1
  · exact hv.first_difference_endpoint_germ (Or.inl hn)
  by_cases h0 : x = 0
  · exact hv.first_difference_endpoint_germ (Or.inr (Or.inl h0))
  by_cases h1 : x = 1
  · exact hv.first_difference_endpoint_germ (Or.inr (Or.inr h1))
  exact hv.first_difference_germ hn h0 h1

#print axioms IsRow.first_sum_endpoint_germ
#print axioms IsRow.first_difference_endpoint_germ
#print axioms IsRow.first_sum_extension_differentiable
#print axioms IsRow.first_difference_extension_differentiable

end CatalanCore.Uniform.Decay.Machine.RH.Beta
