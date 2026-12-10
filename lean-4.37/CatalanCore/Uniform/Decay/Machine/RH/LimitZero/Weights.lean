module

public import CatalanCore.Uniform.Decay.Machine.RH.Ends

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

/-- Multiplying the weights by unit phases preserves the analytic weight hypotheses. -/
theorem weights_unit_mul (e : Ends) (w w' : Fin 9 → Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hu : ∀ I k, ‖u I k‖ = 1) (hw' : ∀ I k z, w' I k z = u I k * w I k z) :
    (∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w' I k) x ∧ w' I k x ≠ 0) ∧
    (∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w' I k x = c) := by
  have hun (I : Fin 9) (k : Fin 4) : u I k ≠ 0 := by
    intro h
    have hh := hu I k
    rw [h, norm_zero] at hh
    exact zero_ne_one hh
  constructor
  · intro I x hx k
    have heq : w' I k = fun z => u I k * w I k z := funext (hw' I k)
    rw [heq]
    exact ⟨analyticAt_const.mul (hw I x hx k).1, mul_ne_zero (hun I k) (hw I x hx k).2⟩
  · intro I
    obtain ⟨c, hc, hcx⟩ := hprod I
    refine ⟨(∏ k, u I k) * c, ?_, ?_⟩
    · rw [norm_mul, norm_prod]
      simp only [hu, Finset.prod_const_one, hc, mul_one]
    · intro x hx
      simp only [hw', Finset.prod_mul_distrib, hcx x hx]

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero
