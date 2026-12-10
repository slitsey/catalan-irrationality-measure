module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

/-- Compare a primitive with continuous approximants using its derivative only in the open interval. -/
 theorem primitive_half_bound_derivative (F D f₀ f₁ : ℝ → ℝ) (A₀ A₁ M₀ M₁ : ℝ)
    (hF : ContinuousOn F (Icc (0:ℝ) (1/2:ℝ)))
    (hd : ∀ s∈Ioo (0:ℝ) (1/2:ℝ), HasDerivAt F (D s) s)
    (hc₀ : Continuous f₀) (hc₁ : Continuous f₁)
    (h₀ : (∫ s in (0:ℝ)..(1/2:ℝ), f₀ s) ≤ A₀)
    (h₁ : (∫ s in (0:ℝ)..(1/2:ℝ), f₁ s) ≤ A₁)
    (herr : ∀ s∈Ioo (0:ℝ) (1/2:ℝ),
      ‖D s-(f₀ s+f₁ s)‖ ≤ M₀*(1/2-s)+M₁) :
    F (1/2)-F 0 ≤ A₀+A₁+M₀/8+M₁/2 := by
  let I₀ : ℝ → ℝ := fun s => ∫ x in (0:ℝ)..s, f₀ x
  let I₁ : ℝ → ℝ := fun s => ∫ x in (0:ℝ)..s, f₁ x
  have hi₀ (s : ℝ) : HasDerivAt I₀ (f₀ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc₀.intervalIntegrable _ _)
      hc₀.aestronglyMeasurable.stronglyMeasurableAtFilter hc₀.continuousAt
  have hi₁ (s : ℝ) : HasDerivAt I₁ (f₁ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc₁.intervalIntegrable _ _)
      hc₁.aestronglyMeasurable.stronglyMeasurableAtFilter hc₁.continuousAt
  let H : ℝ → ℝ := fun s => F s-I₀ s-I₁ s-M₀*(s/2-s^2/2)-M₁*s
  have hH : ContinuousOn H (Icc (0:ℝ) (1/2:ℝ)) := by
    have hI₀ : Continuous I₀ := (fun s => (hi₀ s).continuousAt) |> continuous_iff_continuousAt.mpr
    have hI₁ : Continuous I₁ := (fun s => (hi₁ s).continuousAt) |> continuous_iff_continuousAt.mpr
    exact (((hF.sub hI₀.continuousOn).sub hI₁.continuousOn).sub
      (continuous_const.mul ((continuous_id.div_const 2).sub
        ((continuous_id.pow 2).div_const 2))).continuousOn).sub
      (continuous_const.mul continuous_id).continuousOn
  have hHd (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/2:ℝ)) :
      HasDerivAt H (D s-f₀ s-f₁ s-M₀*(1/2-s)-M₁) s := by
    have hh := (((hd s hs).sub (hi₀ s)).sub (hi₁ s)).sub
      ((((hasDerivAt_id s).div_const 2).sub (((hasDerivAt_id s).pow 2).div_const 2)).const_mul M₀)
    convert hh.sub ((hasDerivAt_id s).const_mul M₁) using 1
    · rfl
    · simp only [id_eq]; norm_num <;> ring
  have hanti : AntitoneOn H (Icc (0:ℝ) (1/2:ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1/2)) hH
    · intro s hs
      rw [interior_Icc] at hs
      exact (hHd s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hh := (le_abs_self (D s-(f₀ s+f₁ s))).trans (herr s hs)
      simpa only [Real.norm_eq_abs] using (by linarith : D s-f₀ s-f₁ s-M₀*(1/2-s)-M₁≤0)
  have hb := hanti (show (0:ℝ)∈Icc (0:ℝ) (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)∈Icc (0:ℝ) (1/2:ℝ) by norm_num) (by norm_num)
  dsimp only [H,I₀,I₁] at hb
  norm_num at hb
  linarith

#print axioms primitive_half_bound_derivative
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


