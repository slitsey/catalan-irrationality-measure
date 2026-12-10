module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Filter Topology Complex

noncomputable def dividedDifference (f : ℂ → ℂ) (w : ℂ) : ℂ → ℂ :=
  Function.update (fun z => (f z-f w)/(z-w)) w (deriv f w)

theorem dividedDifference_continuousOn {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {w : ℂ} (hw : w ∈ U) :
    ContinuousOn (dividedDifference f w) U := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases he : z=w
  · subst z
    exact (hf.differentiableAt (hU.mem_nhds hw)).hasDerivAt.continuousAt_div
  · have hh : ContinuousAt (fun z => (f z-f w)/(z-w)) z :=
      ((hf.differentiableAt (hU.mem_nhds hz)).continuousAt.sub_const _).div
        (continuousAt_id.sub_const _) (sub_ne_zero.mpr he)
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds he] with z hz
    simp [dividedDifference,Function.update,hz,hz.symm]

theorem dividedDifference_identity (f : ℂ → ℂ) (w z : ℂ) :
    f z = f w+(z-w)*dividedDifference f w z := by
  by_cases hz : z=w
  · subst z; simp
  · simp only [dividedDifference,Function.update_of_ne hz]
    field_simp [sub_ne_zero.mpr hz]
    ring

theorem path_dividedDifference_identity (f : ℂ → ℂ) (w : ℂ) (τ T : ℝ → ℂ) (a s : ℝ)
    (ht : τ s-w = ((s-a:ℝ):ℂ)*T s) :
    f (τ s) = f w+((s-a:ℝ):ℂ)*(dividedDifference f w (τ s)*T s) := by
  rw [dividedDifference_identity f w (τ s),ht]
  ring

#print axioms dividedDifference_continuousOn
#print axioms path_dividedDifference_identity
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
