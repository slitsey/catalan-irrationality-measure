module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set

/-- Integration by parts along an upper arc parameterized by Im W. Interior
regularity suffices: no derivative at the branch point is required. -/
theorem arc_moment {a b : ℝ} {γ dγ w v : ℝ → ℂ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdγ : ∀ t ∈ Ioo a b, HasDerivAt γ (dγ t) t)
    (hdw : ∀ t ∈ Ioo a b, HasDerivAt w Complex.I t)
    (hdv : ∀ t ∈ Ioo a b, HasDerivAt v (w t * dγ t) t)
    (hint : IntervalIntegrable (fun t => γ t * Complex.I) volume a b) :
    (∫ t in a..b, (γ t).im) =
      (v b).re - (v a).re - ((γ b * w b).re - (γ a * w a).re) := by
  have hd : ∀ t ∈ Ioo a b,
      HasDerivAt (fun t => γ t * w t - v t) (γ t * Complex.I) t := by
    intro t ht
    convert ((hdγ t ht).mul (hdw t ht)).sub (hdv t ht) using 1 <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((hγ.mul hw).sub hv) hd hint
  have hr := congrArg Complex.re he
  have hc := Complex.reCLM.intervalIntegral_comp_comm hint
  have hn : (∫ t in a..b, (γ t * Complex.I).re) =
      -(∫ t in a..b, (γ t).im) := by
    change (∫ t in a..b, (γ t * Complex.I).re) = _
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact intervalIntegral.integral_neg
  change (∫ t in a..b, (γ t * Complex.I).re) = (∫ t in a..b, γ t * Complex.I).re at hc
  rw [hn] at hc
  rw [← hc] at hr
  change -(∫ t in a..b, (γ t).im) = ((γ b * w b - v b) - (γ a * w a - v a)).re at hr
  simp only [Complex.sub_re] at hr
  linarith

theorem arc_moment_junction {a b : ℝ} {γ dγ w v : ℝ → ℂ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdγ : ∀ t ∈ Ioo a b, HasDerivAt γ (dγ t) t)
    (hdw : ∀ t ∈ Ioo a b, HasDerivAt w Complex.I t)
    (hdv : ∀ t ∈ Ioo a b, HasDerivAt v (w t * dγ t) t)
    (hint : IntervalIntegrable (fun t => γ t * Complex.I) volume a b)
    (hstart : w a = 0) (hvstart : v a = 0)
    (hj : (γ b).im = 0) (hu : (w b).re = 0) :
    (∫ t in a..b, (γ t).im) = (v b).re := by
  rw [arc_moment hab hγ hw hv hdγ hdw hdv hint, hstart, hvstart]
  simp [Complex.mul_re, hj, hu]

/-- Orientation from the real junction to the upper tip, with dW=i dt. -/
theorem arc_moment_tip {a b : ℝ} {γ dγ w v : ℝ → ℂ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdγ : ∀ t ∈ Ioo a b, HasDerivAt γ (dγ t) t)
    (hdw : ∀ t ∈ Ioo a b, HasDerivAt w Complex.I t)
    (hdv : ∀ t ∈ Ioo a b, HasDerivAt v (w t * dγ t) t)
    (hint : IntervalIntegrable (fun t => γ t * Complex.I) volume a b)
    (htip : w b = 0) (hvtip : v b = 0)
    (hj : (γ a).im = 0) (hu : (w a).re = 0) :
    (∫ t in a..b, (γ t).im) = -(v a).re := by
  rw [arc_moment hab hγ hw hv hdγ hdw hdv hint, htip, hvtip]
  simp [Complex.mul_re, hj, hu]

#print axioms arc_moment
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
