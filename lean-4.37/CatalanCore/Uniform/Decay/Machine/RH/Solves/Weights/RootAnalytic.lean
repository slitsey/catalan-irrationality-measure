module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Roots
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set

/-- The principal product and the cut-free expression agree on the left real ray. -/
theorem sq_eq_leftSq_real (x : ℝ) (hx : x < -1) : Beta.sq (x : ℂ) = leftSq (x : ℂ) := by
  let E : ℂ := Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ))
  have hE : E * E = -1 := by
    dsimp [E]
    rw [← Complex.exp_add]
    convert Complex.exp_pi_mul_I using 1 <;> ring
  have hm : ((x : ℂ) - 1) ^ (1 / 2 : ℂ) =
      (1 - (x : ℂ)) ^ (1 / 2 : ℂ) * E := by
    have hh := Complex.ofReal_cpow_of_nonpos (show x - 1 ≤ 0 by linarith) (1 / 2 : ℂ)
    convert hh using 1 <;> push_cast <;> congr 1 <;> ring
  have hp : ((x : ℂ) + 1) ^ (1 / 2 : ℂ) =
      (-1 - (x : ℂ)) ^ (1 / 2 : ℂ) * E := by
    have hh := Complex.ofReal_cpow_of_nonpos (show x + 1 ≤ 0 by linarith) (1 / 2 : ℂ)
    convert hh using 1 <;> push_cast <;> congr 1 <;> ring
  rw [Beta.sq, hm, hp, leftSq]
  calc
    _ = (1 - (x : ℂ)) ^ (1 / 2 : ℂ) * (-1 - (x : ℂ)) ^ (1 / 2 : ℂ) * (E * E) := by ring
    _ = _ := by rw [hE]; ring

/-- The principal product has the same local analytic branch as the cut-free
expression at every point of the left real ray. -/
theorem sq_eventuallyEq_leftSq_real (x : ℝ) (hx : x < -1) :
    Beta.sq =ᶠ[𝓝 (x : ℂ)] leftSq := by
  apply eventuallyEq_of_sq_eq (sq_continuousAt_left x hx)
    (leftSq_analyticAt (by simpa using hx)).continuousAt (sq_eq_leftSq_real x hx)
  · exact sq_ne_zero (by intro h; have := congrArg Complex.re h; simp at this; linarith)
      (by intro h; have := congrArg Complex.re h; simp at this; linarith)
  · intro z
    rw [Beta.sq_squared, leftSq_squared]

/-- Analyticity on the left real ray follows from cancellation of the two cuts. -/
theorem sq_analyticAt_left_real (x : ℝ) (hx : x < -1) : AnalyticAt ℂ Beta.sq (x : ℂ) :=
  (leftSq_analyticAt (by simpa using hx)).congr (sq_eventuallyEq_leftSq_real x hx).symm

/-- The expected cut-free identity on the whole left half-plane. -/
theorem sq_eq_leftSq {z : ℂ} (hz : z.re < -1) : Beta.sq z = leftSq z := by
  have ho : IsOpen {z : ℂ | z.re < -1} := isOpen_lt Complex.continuous_re continuous_const
  have hf : AnalyticOnNhd ℂ Beta.sq {z : ℂ | z.re < -1} := by
    intro w hw
    by_cases hwi : w.im = 0
    · have heq : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hwi]
      rw [heq]
      exact sq_analyticAt_left_real w.re hw
    · exact Beta.differentiableOn_sq.analyticOnNhd
        (isOpen_ne_fun Complex.continuous_im continuous_const) w hwi
  have hg : AnalyticOnNhd ℂ leftSq {z : ℂ | z.re < -1} := fun _ hw => leftSq_analyticAt hw
  have hbase : (-2 : ℂ) ∈ {z : ℂ | z.re < -1} := by norm_num
  have heq : Beta.sq =ᶠ[𝓝 (-2 : ℂ)] leftSq := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using sq_eventuallyEq_leftSq_real (-2) (by norm_num)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_lt (-1)).isPreconnected hbase heq hz

/-- Analyticity of the principal product outside the real slit. -/
theorem sq_analyticAt_real (x : ℝ) (hx : x < -1 ∨ 1 < x) : AnalyticAt ℂ Beta.sq (x : ℂ) := by
  rcases hx with hx | hx
  · exact sq_analyticAt_left_real x hx
  · apply AnalyticAt.mul
    · exact (analyticAt_id.sub analyticAt_const).cpow analyticAt_const (Or.inl (by simp; linarith))
    · exact (analyticAt_id.add analyticAt_const).cpow analyticAt_const (Or.inl (by simp; linarith))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

