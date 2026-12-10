module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.RatioMaximum
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Propagation
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Ratios

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

/-- The two row-band phases agree for nonzero solutions with unit phase changes. -/
theorem phase_eq_one (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ) (t : ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hu : ∀ I k, ‖u I k‖ = 1) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hL : u 1 0 = 1) (hR : u 7 0 = t⁻¹)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f')
    (h0 : ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0)
    (h0' : ∃ z k, z.im ≠ 0 ∧ f' k z ≠ 0) : t = 1 := by
  have hun (I : Fin 9) (k : Fin 4) : u I k ≠ 0 := by
    intro h
    have hh := hu I k
    rw [h, norm_zero] at hh
    exact zero_ne_one hh
  obtain ⟨a, b, ha, hb⟩ := exists_constant_ratios_of_one e v w w' f f' u hw hun hw' hf hf'
    (exists_constant_ratio_above e v w w' f f' u hw hprod hu hw' hf hf' h0')
  have hn := component_ne_zero e v w f hw hprod hf h0
  have ha0 : a 0 ≠ 0 := by
    intro h
    have hh := ha 0 Complex.I (by simp)
    rw [h, zero_mul] at hh
    exact hn 0 Complex.I (by simp) hh
  obtain ⟨hw1, hprod1⟩ := weights_unit_mul e w w' u hw hprod hu hw'
  have hn' := component_ne_zero e v w' f' hw1 hprod1 hf' h0'
  exact phase_eq_one_of_constant_ratios e v w w' f f' u a b t hw hw' hf hf'
    (fun k z hz => hn' k z (ne_of_lt hz)) ha hb ha0 hL hR

#print axioms phase_eq_one

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero
