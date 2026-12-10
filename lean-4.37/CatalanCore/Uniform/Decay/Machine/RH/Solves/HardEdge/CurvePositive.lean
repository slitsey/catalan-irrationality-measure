module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PositiveMeet

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- The curve's hard-edge coefficient is positive real at minus one. -/
theorem curve_positive_meet {P : CatalanMeasure.Parametric.Parameters} (C : Curve P) :
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a (-1) ∧ AnalyticAt ℂ b (-1) ∧
      (b (-1)).im = 0 ∧ 0 < (b (-1)).re ∧
      (∀ᶠ x : ℝ in 𝓝[<] (-1), (b x).im = 0) ∧
      ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
        C.y 0 z = a z + b z * (z + 1) ^ (-1 / 2 : ℂ) ∧
        C.y 2 z = a z - b z * (z + 1) ^ (-1 / 2 : ℂ) := by
  have hband : ∀ᶠ x : ℝ in 𝓝[<] (-1), star (C.y 0 x) = C.y 2 x ∧ 0 < (C.y 2 x).im := by
    have hnear : ∀ᶠ x : ℝ in 𝓝[<] (-1), C.uL < x := nhdsWithin_le_nhds (lt_mem_nhds C.order.1)
    filter_upwards [hnear, self_mem_nhdsWithin] with x hx hx1
    change x < -1 at hx1
    have hxi : x ∈ C.toEnds.interval 1 := by simpa [Ends.interval] using And.intro hx hx1
    have hr := (C.y_real 1 x hxi (by linarith) 0).2
    have hi := C.row_band x (Or.inl hxi)
    refine ⟨?_, hi⟩
    simpa [Ends.sheet] using hr
  have h := hard_meet_positive C.end_neg_one.1 hband
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] using h

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

