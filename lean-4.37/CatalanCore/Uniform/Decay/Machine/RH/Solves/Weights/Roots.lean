module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set

/-- The formula for a principal square root continued from the upper side. -/
noncomputable def upperSqrt (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) + (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * Complex.I

noncomputable def upperSq (z : ℂ) : ℂ := upperSqrt (z - 1) * upperSqrt (z + 1)

theorem upperSqrt_continuous : Continuous upperSqrt := by unfold upperSqrt; fun_prop

theorem upperSq_continuous : Continuous upperSq := by
  exact (upperSqrt_continuous.comp (continuous_id.sub continuous_const)).mul
    (upperSqrt_continuous.comp (continuous_id.add continuous_const))

/-- Reflection changes the signs of both principal factors. -/
theorem sqrt_eq_upperSqrt (z : ℂ) : Complex.sqrt z =
    if 0 ≤ z.im then upperSqrt z else star (upperSqrt z) := by
  rw [Complex.sqrt_eq_real_add_ite]
  by_cases hz : 0 ≤ z.im
  · simp only [hz, if_true, one_mul, upperSqrt]
  · simp only [hz, if_false, neg_one_mul, upperSqrt, map_add, map_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem sq_eq_upperSq (z : ℂ) : Beta.sq z =
    if 0 ≤ z.im then upperSq z else star (upperSq z) := by
  have hs : Beta.sq z = Complex.sqrt (z - 1) * Complex.sqrt (z + 1) := by
    simp only [Beta.sq, Complex.sqrt, one_div]
  rw [hs, sqrt_eq_upperSqrt, sqrt_eq_upperSqrt]
  simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.add_im, add_zero]
  by_cases hz : 0 ≤ z.im
  · simp only [hz, if_true, upperSq]
  · simp only [hz, if_false, upperSq]
    rw [star_mul]
    ring

/-- On the negative real axis the upper-side square root is purely imaginary. -/
theorem upperSqrt_neg_real (x : ℝ) (hx : x < 0) :
    upperSqrt (x : ℂ) = (Real.sqrt (-x) : ℂ) * Complex.I := by
  have ha : (|x| + x) / 2 = 0 := by rw [abs_of_neg hx]; ring
  have hb : (|x| - x) / 2 = -x := by rw [abs_of_neg hx]; ring
  simp only [upperSqrt, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, ha, hb,
    Real.sqrt_zero, Complex.ofReal_zero, zero_add]

theorem upperSq_real_left (x : ℝ) (hx : x < -1) : star (upperSq (x : ℂ)) = upperSq (x : ℂ) := by
  have hm : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; ring
  have hp : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [upperSq, hm, hp, upperSqrt_neg_real _ (by linarith), upperSqrt_neg_real _ (by linarith)]
  simp only [map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Although its individual factors have cuts here, their product is continuous. -/
theorem sq_continuousAt_left (x : ℝ) (hx : x < -1) : ContinuousAt Beta.sq (x : ℂ) := by
  have hval : Beta.sq (x : ℂ) = upperSq (x : ℂ) := by rw [sq_eq_upperSq]; simp
  have h1 : Tendsto upperSq (𝓝 (x : ℂ)) (𝓝 (upperSq (x : ℂ))) := upperSq_continuous.continuousAt.tendsto
  have h2 : Tendsto (fun z => star (upperSq z)) (𝓝 (x : ℂ)) (𝓝 (upperSq (x : ℂ))) := by
    rw [← upperSq_real_left x hx]
    exact (continuous_star.comp upperSq_continuous).continuousAt.tendsto
  have hh := h1.if' h2 (p := fun z : ℂ => 0 ≤ z.im)
  change Tendsto Beta.sq (𝓝 (x : ℂ)) (𝓝 (Beta.sq (x : ℂ)))
  rw [hval]
  exact hh.congr' (Filter.Eventually.of_forall (fun z => (sq_eq_upperSq z).symm))

/-- Two continuous choices of the same nonzero square root agree near a point
where they agree. -/
theorem eventuallyEq_of_sq_eq {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hval : f x = g x)
    (hn : f x ≠ 0) (hsq : ∀ z, f z ^ 2 = g z ^ 2) : f =ᶠ[𝓝 x] g := by
  have hsum : f x + g x ≠ 0 := by
    rw [← hval, ← two_mul]
    exact mul_ne_zero (by norm_num) hn
  filter_upwards [(hf.add hg).eventually_ne hsum] with z hz
  have hh : (f z - g z) * (f z + g z) = 0 := by linear_combination hsq z
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz)

/-- The cut-free left-ray expression. -/
noncomputable def leftSq (z : ℂ) : ℂ := -(1 - z) ^ (1 / 2 : ℂ) * (-1 - z) ^ (1 / 2 : ℂ)

theorem leftSq_squared (z : ℂ) : leftSq z ^ 2 = z ^ 2 - 1 := by
  have h (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = a := by
    simpa only [one_div] using Complex.cpow_ofNat_inv_pow a 2
  simp only [leftSq, mul_pow, neg_sq, h]
  ring

theorem leftSq_analyticAt {z : ℂ} (hz : z.re < -1) : AnalyticAt ℂ leftSq z := by
  apply AnalyticAt.mul
  · exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (Or.inl (by simp; linarith))).neg
  · exact (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (Or.inl (by simp; linarith))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights


