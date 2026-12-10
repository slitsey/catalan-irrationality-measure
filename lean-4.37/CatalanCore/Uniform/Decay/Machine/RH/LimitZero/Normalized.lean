module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Product
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Extension

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Squaring the four-component product and multiplying by the endpoint polynomial
removes all fractional powers from the normalization. -/
def normalizedProduct (e : Ends) (f : Fin 4 → ℂ → ℂ) (z : ℂ) : ℂ :=
  (∏ k, f k z) ^ 2 * endPolynomial e z

/-- Away from the ends the normalized product modulus is locally an analytic norm,
including at interior points of the real intervals. -/
theorem normalizedProduct_locally_norm (e : Ends) (v : ℤ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hf : e.LimitRow v w f) (x : ℂ) (hx : x ∉ endSet e) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → ‖normalizedProduct e f z‖ = ‖F z‖ := by
  by_cases hxim : x.im = 0
  · have hxeq : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hxim]
    rw [hxeq] at hx ⊢
    obtain ⟨I, hI⟩ := exists_interval_of_not_mem_endSet e x.re hx
    obtain ⟨F, c, hF, hc, hFeq⟩ := product_jump e v w f hw hprod hf I x.re hI
    refine ⟨fun z => F z ^ 2 * endPolynomial e z,
      (hF.pow 2).mul (analyticAt_endPolynomial e _), ?_⟩
    filter_upwards [hFeq] with z hz hzim
    rcases lt_or_gt_of_ne hzim with hneg | hpos
    · have hnorm : ‖∏ k, f k z‖ = ‖F z‖ := by
        simpa only [norm_mul, hc, mul_one] using congrArg norm (hz.2 hneg)
      simp only [normalizedProduct, norm_mul, norm_pow, hnorm]
    · rw [normalizedProduct, hz.1 hpos]
  · have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    have hfa (k : Fin 4) : AnalyticAt ℂ (f k) x := (hf.holo k).analyticOnNhd ho x hxim
    refine ⟨normalizedProduct e f, ?_, Filter.Eventually.of_forall (fun _ _ => rfl)⟩
    exact ((Finset.analyticAt_fun_prod Finset.univ (fun k _ => hfa k)).pow 2).mul (analyticAt_endPolynomial e x)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

