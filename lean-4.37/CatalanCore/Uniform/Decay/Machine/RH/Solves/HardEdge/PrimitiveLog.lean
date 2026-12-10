module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

/-- Near its zero boundary value, the reciprocal-root primitive has the canonical logarithm value. -/
theorem CurveData.primitive_log {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → X.B z = Complex.log (-Beta.z₂ z) := by
  have hc : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (-1), ‖X.B z‖ < Real.pi :=
    X.primitive.1.norm.tendsto.eventually (gt_mem_nhds (by simpa [X.primitive.2] using Real.pi_pos))
  have hc' := eventually_nhdsWithin_iff.mp hc
  filter_upwards [hc', X.open_set.mem_nhds X.center] with z hsmall hz
  intro him
  have hn := hsmall him.le
  have hlow : -Real.pi < (X.B z).im := by
    have hh := neg_le_abs (X.B z).im
    have hb := Complex.abs_im_le_norm (X.B z)
    linarith
  have hhigh : (X.B z).im ≤ Real.pi :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hn.le
  have hq := (X.upper z hz him).2.2.2.2.2.2.2
  have he : -Beta.z₂ z = Complex.exp (X.B z) := by linear_combination -hq
  exact ((congrArg Complex.log he).trans (Complex.log_exp hlow hhigh)).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
