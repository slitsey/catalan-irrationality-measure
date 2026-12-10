module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def regularizer (P : Parameters) (x : ℝ) : ℝ :=
  P.g0/P.n0 * Real.log ‖Beta.z₂ x‖ - P.h0/P.n0 * Real.log |1-1/x| +
    (P.n0+P.b0+P.q0+P.g0)/P.n0 * Real.log |x|

/-- The normalized period is independent of the primitive constants and is a path integral. -/
theorem period_eq_path_integral {P : Parameters} (S : PreparedCurve P)
    (γ γ' : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1))
    (hγupper : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ (γ x).im)
    (hγstrict : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < (γ x).im)
    (hγderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' x) x)
    (hγ0 : γ 0 = (S.ends.uL : ℂ)) (hγ1 : γ 1 = (S.ends.m₂ : ℂ))
    (hi : IntervalIntegrable (fun x => γ' x *
      (correctedSheet P S.y 0 (γ x) - correctedSheet P S.y 2 (γ x))) volume 0 1) :
    S.period = regularizer P S.ends.m₂ - regularizer P S.ends.uL -
      (∫ x in (0 : ℝ)..1, γ' x *
        (correctedSheet P S.y 0 (γ x) - correctedSheet P S.y 2 (γ x))).re := by
  have hc : ContinuousOn (fun x => S.g 0 (γ x) - S.g 2 (γ x)) (Icc 0 1) :=
    ((S.integrals.g_cont 0).sub (S.integrals.g_cont 2)).comp hγ hγupper
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => S.g 0 (γ x) - S.g 2 (γ x))
        (γ' x * (correctedSheet P S.y 0 (γ x) - correctedSheet P S.y 2 (γ x))) x := by
    intro x hx
    have hh : HasDerivAt (fun z => S.g 0 z - S.g 2 z)
        (correctedSheet P S.y 0 (γ x) - correctedSheet P S.y 2 (γ x)) (γ x) := by
      simpa only [correctedSheet, Pi.sub_def] using
        (S.integrals.g_deriv 0 (γ x) (hγstrict x hx)).sub (S.integrals.g_deriv 2 (γ x) (hγstrict x hx))
    simpa only [Function.comp_def, smul_eq_mul] using hh.scomp x (hγderiv x hx)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1) hc hd hi
  rw [hγ0, hγ1] at hint
  have hleft := S.integrals.g_row_left
  rw [hint]
  dsimp [PreparedCurve.period, regularizer]
  simp only [Complex.sub_re] at hleft ⊢
  linarith

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

