module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Normalized
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.NormalizationBounds

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set Bornology

/-- The degree-six endpoint polynomial exactly compensates the squared product's
order minus six at infinity. -/
theorem normalizedProduct_bound_at_infty (e : Ends) (v : ℤ) (f : Fin 4 → ℂ → ℂ)
    (hinfty : ∀ k, ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 →
      ‖f k z‖ ≤ C * ‖z‖ ^ ((![v - 1, 0, -1, -v - 1] : Fin 4 → ℤ) k)) :
    ∃ C : ℝ, ∀ᶠ z in cobounded ℂ, z.im ≠ 0 → ‖normalizedProduct e f z‖ ≤ C := by
  let L := cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}
  let a : Fin 4 → ℝ := fun k => ((![v - 1, 0, -1, -v - 1] : Fin 4 → ℤ) k : ℝ)
  have hr : ∀ᶠ z in L, 0 < ‖z‖ := by
    filter_upwards [(eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)).filter_mono inf_le_left] with z hz
    linarith
  have hf : ∀ k, ∃ C : ℝ, ∀ᶠ z in L, ‖f k z‖ ≤ C * ‖z‖ ^ a k := by
    intro k
    obtain ⟨C, hC⟩ := hinfty k
    refine ⟨C, ?_⟩
    apply eventually_inf_principal.mpr
    filter_upwards [hC] with z hz hznon
    simpa only [a, Real.rpow_intCast] using hz hznon
  obtain ⟨C, hC0, hC⟩ := norm_product_eventually_le_rpow L f (fun z => ‖z‖) a hr hf
  have hCb : ∀ᶠ z in cobounded ℂ, z.im ≠ 0 → ‖∏ k, f k z‖ ≤ C * ‖z‖ ^ (-3 : ℝ) := by
    have hh := eventually_inf_principal.mp hC
    simpa only [a, infty_order_sum v, Set.mem_setOf_eq] using hh
  obtain ⟨D, hD0, hD⟩ := endPolynomial_norm_le e
  refine ⟨C ^ 2 * D, ?_⟩
  filter_upwards [hCb, eventually_cobounded_le_norm (E := ℂ) (1 : ℝ)] with z hz hz1 hznon
  have hzpos : 0 < ‖z‖ := by linarith
  change ‖(∏ k, f k z) ^ 2 * endPolynomial e z‖ ≤ C ^ 2 * D
  exact norm_sq_mul_le_of_orders (b := 6) hC0 hD0 hzpos (hz hznon)
    ((hD z hz1).trans_eq (congrArg (fun t : ℝ => D * t) (Real.rpow_natCast ‖z‖ 6).symm)) (by norm_num)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero


