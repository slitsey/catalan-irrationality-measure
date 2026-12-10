module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Basic

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Constant ratios on the two half-planes obey the interval exchange. -/
theorem constant_ratios_jump (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ) (a b : Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f')
    (hn : ∀ k z, z.im < 0 → f' k z ≠ 0)
    (ha : ∀ k z, 0 < z.im → f k z = a k * f' k z)
    (hb : ∀ k z, z.im < 0 → f k z = b k * f' k z)
    (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) (k : Fin 4) :
    b (Ends.sheet I k) = a k * u I k := by
  obtain ⟨F, hF, hFeq⟩ := hf.jump I x hx k
  obtain ⟨G, hG, hGeq⟩ := hf'.jump I x hx k
  have hFG : F =ᶠ[𝓝 (x : ℂ)] (fun z => a k * G z) := by
    apply analyticAt_eventuallyEq_of_above hF (analyticAt_const.mul hG)
    filter_upwards [hFeq, hGeq] with z hz hz'
    intro hzpos
    change F z = a k * G z
    rw [← hz.1 hzpos, ← hz'.1 hzpos]
    exact ha k z hzpos
  have hwn : ∀ᶠ z in 𝓝 (x : ℂ), w I k z ≠ 0 :=
    (hw I x hx k).1.continuousAt.eventually_ne (hw I x hx k).2
  obtain ⟨z, hz, h1, h2, h3, h4⟩ := exists_below_of_eventually
    (hFeq.and (hGeq.and (hFG.and hwn)))
  have heq : b (Ends.sheet I k) * (f' (Ends.sheet I k) z * w I k z) =
      (a k * u I k) * (f' (Ends.sheet I k) z * w I k z) := by
    calc
      _ = f (Ends.sheet I k) z * w I k z := by rw [hb _ z hz]; ring
      _ = F z := h1.2 hz
      _ = a k * G z := h3
      _ = _ := by rw [← h2.2 hz, hw']; ring
  exact mul_right_cancel₀ (mul_ne_zero (hn _ z hz) h4) heq

/-- The two row bands force the phase to be one once the ratios are constant. -/
theorem phase_eq_one_of_constant_ratios (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ) (a b : Fin 4 → ℂ) (t : ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f')
    (hn : ∀ k z, z.im < 0 → f' k z ≠ 0)
    (ha : ∀ k z, 0 < z.im → f k z = a k * f' k z)
    (hb : ∀ k z, z.im < 0 → f k z = b k * f' k z)
    (ha0 : a 0 ≠ 0) (hL : u 1 0 = 1) (hR : u 7 0 = t⁻¹) : t = 1 := by
  have hxL : (e.uL + -1) / 2 ∈ e.interval 1 := by
    change e.uL < (e.uL + -1) / 2 ∧ (e.uL + -1) / 2 < -1
    constructor <;> linarith [e.order.1]
  have hxR : (e.m₁ + e.m₂) / 2 ∈ e.interval 7 := by
    change e.m₁ < (e.m₁ + e.m₂) / 2 ∧ (e.m₁ + e.m₂) / 2 < e.m₂
    constructor <;> linarith [e.order.2.2.2.2.2.2.2]
  have h1 := constant_ratios_jump e v w w' f f' u a b hw hw' hf hf' hn ha hb 1 _ hxL 0
  have h7 := constant_ratios_jump e v w w' f f' u a b hw hw' hf hf' hn ha hb 7 _ hxR 0
  have h1' : b 2 = a 0 := by simpa [Ends.sheet, hL] using h1
  have h7' : b 2 = a 0 * t⁻¹ := by simpa [Ends.sheet, hR] using h7
  have ht : t⁻¹ = 1 := by
    apply mul_left_cancel₀ ha0
    rw [← h7', h1', mul_one]
  simpa only [inv_eq_one] using ht

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

