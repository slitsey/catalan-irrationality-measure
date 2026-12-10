module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Normalized
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.NormalizationBounds

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set Bornology

/-- The endpoint polynomial vanishes at every simple end. -/
theorem endPolynomial_zero_of_endOrder (e : Ends) (p : ℝ × (Fin 4 → ℝ))
    (hp : p ∈ e.endOrder) (hhard : ¬(p.1 = -1 ∨ p.1 = 1)) :
    endPolynomial e (p.1 : ℂ) = 0 := by
  simp only [Ends.endOrder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [endPolynomial, simpleEnds, Fin.prod_univ_succ]

/-- The normalized product is bounded near every prescribed end. -/
theorem normalizedProduct_bound_at_end (e : Ends) (f : Fin 4 → ℂ → ℂ)
    (hends : ∀ p ∈ e.endOrder, ∀ k, ∃ C : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ),
      z.im ≠ 0 → ‖f k z‖ ≤ C * ‖z - p.1‖ ^ p.2 k)
    (p : ℝ × (Fin 4 → ℝ)) (hp : p ∈ e.endOrder) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 → ‖normalizedProduct e f z‖ ≤ C := by
  let L := 𝓝[{z : ℂ | z.im ≠ 0}] (p.1 : ℂ)
  have hr : ∀ᶠ z : ℂ in L, 0 < ‖z - p.1‖ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro heq
    exact hz (by simp [heq])
  have hfb : ∀ k, ∃ C : ℝ, ∀ᶠ z in L, ‖f k z‖ ≤ C * ‖z - p.1‖ ^ p.2 k := by
    intro k
    obtain ⟨C, hC⟩ := hends p hp k
    exact ⟨C, eventually_nhdsWithin_iff.mpr hC⟩
  obtain ⟨C, hC0, hC⟩ := norm_product_eventually_le_rpow L f (fun z => ‖z - p.1‖) p.2 hr hfb
  have hCb : ∀ᶠ z in 𝓝 (p.1 : ℂ), z.im ≠ 0 →
      ‖∏ k, f k z‖ ≤ C * ‖z - p.1‖ ^ (∑ k, p.2 k) := eventually_nhdsWithin_iff.mp hC
  by_cases hhard : p.1 = -1 ∨ p.1 = 1
  · let D := ‖endPolynomial e (p.1 : ℂ)‖ + 1
    have hD0 : 0 ≤ D := by dsimp [D]; positivity
    have hDb : ∀ᶠ z in 𝓝 (p.1 : ℂ), ‖endPolynomial e z‖ < D :=
      (analyticAt_endPolynomial e _).continuousAt.norm.eventually
        (eventually_lt_nhds (lt_add_one _))
    refine ⟨C ^ 2 * D, ?_⟩
    filter_upwards [hCb, hDb] with z hz hzD hznon
    have hrz : 0 < ‖z - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by intro heq; exact hznon (by simp [heq])))
    have hgz : ‖∏ k, f k z‖ ≤ C * ‖z - p.1‖ ^ (0 : ℝ) := by
      simpa only [end_order_sum e p hp, if_pos hhard] using hz hznon
    change ‖(∏ k, f k z) ^ 2 * endPolynomial e z‖ ≤ C ^ 2 * D
    exact norm_sq_mul_le_of_orders (b := 0) hC0 hD0 hrz hgz
      (by simpa only [Real.rpow_zero, mul_one] using hzD.le) (by norm_num)
  · obtain ⟨D, hD0, hD⟩ := analyticAt_eventually_norm_le_mul_norm_sub
      (analyticAt_endPolynomial e (p.1 : ℂ)) (endPolynomial_zero_of_endOrder e p hp hhard)
    refine ⟨C ^ 2 * D, ?_⟩
    filter_upwards [hCb, hD] with z hz hzD hznon
    have hrz : 0 < ‖z - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by intro heq; exact hznon (by simp [heq])))
    have hgz : ‖∏ k, f k z‖ ≤ C * ‖z - p.1‖ ^ (-(1 / 2 : ℝ)) := by
      simpa only [end_order_sum e p hp, if_neg hhard] using hz hznon
    change ‖(∏ k, f k z) ^ 2 * endPolynomial e z‖ ≤ C ^ 2 * D
    exact norm_sq_mul_le_of_orders (b := 1) hC0 hD0 hrz hgz
      (by simpa only [Real.rpow_one] using hzD) (by norm_num)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

