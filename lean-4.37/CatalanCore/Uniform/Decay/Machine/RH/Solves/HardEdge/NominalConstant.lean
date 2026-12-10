module

public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric

/-- Cancellation of the logarithmic derivative of the nominal row weight. -/
theorem nominal_factor_hasDerivAt_zero (h c : ℤ) {A : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hA : HasDerivAt A (-(h : ℂ) / (z - 1) + ((h + c : ℤ) : ℂ) / z) z) :
    HasDerivAt (fun w => (1 - 1 / w) ^ h * w ^ (-c) * Complex.exp (A w)) 0 z := by
  have hb0 : 1 - 1 / z ≠ 0 := by
    intro he
    have he' : 1 / z = 1 := by linear_combination -he
    have : z = 1 := by field_simp at he'; linear_combination -he'
    exact hz1 this
  have hb : HasDerivAt (fun w : ℂ => 1 - 1 / w) (1 / z ^ 2) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).inv hz) using 1 <;>
      simp [one_div, Pi.sub_def, Pi.inv_def] <;> ring
  have hp := (hasDerivAt_zpow h (1 - 1 / z) (Or.inl hb0)).scomp z hb
  have hq := hasDerivAt_zpow (-c) z (Or.inl hz)
  have hh := (hp.mul hq).mul hA.cexp
  convert hh using 1 <;> try rfl
  all_goals try simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul, Int.cast_neg, Int.cast_add, zpow_sub₀ hb0, zpow_sub₀ hz, zpow_one]
  all_goals field_simp [hz, hz1, hb0]
  all_goals ring

/-- A vanishing derivative on a neighborhood fixes the value throughout a smaller ball. -/
theorem constant_germ_of_hasDerivAt_zero {f : ℂ → ℂ} {e : ℂ}
    (hf : ∀ᶠ z in 𝓝 e, HasDerivAt f 0 z) : ∀ᶠ z in 𝓝 e, f z = f e := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hf
  filter_upwards [ball_mem_nhds e hr] with z hz
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball e r).isPreconnected
    (fun w hw => (hball hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hball hw).deriv) hz (mem_ball_self hr)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
