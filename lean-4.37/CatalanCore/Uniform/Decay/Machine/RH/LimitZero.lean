module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Proof

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 5: the limit problem has only the zero solution -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-- **Piece 5.** Two nonzero solutions of the limit problem, whose weights differ by constants of absolute value one, by nothing on the left row band, and by `t` on the
right row band, have `t = 1`. So the limit problem has only the zero solution for every `t` but one. -/
theorem limit_zero (e : Ends) (v : ℤ) (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ) (u : Fin 9 → Fin 4 → ℂ) (t : ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hu : ∀ I k, ‖u I k‖ = 1) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hL : u 1 0 = 1 ∧ u 1 2 = 1) (hR : u 7 0 = t⁻¹ ∧ u 7 2 = t)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f') (h0 : ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0) (h0' : ∃ z k, z.im ≠ 0 ∧ f' k z ≠ 0) : t = 1 := by
  exact LimitZero.phase_eq_one e v w w' f f' u t hw hprod hu hw' hL.1 hR.1 hf hf' h0 h0'

end CatalanCore.Uniform.Decay.Machine.RH

