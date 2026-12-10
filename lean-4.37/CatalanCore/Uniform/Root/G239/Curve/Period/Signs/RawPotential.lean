module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.BandPotential
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Potential

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open PeriodContinuity

noncomputable def preparedPotential {P : Parameters} (S : PreparedCurve P) (η : ℝ) : ℂ → ℝ :=
  correctedPotential (fun z => S.g 0 z-S.g 2 z) (-(P.g0/P.n0)) (P.h0/P.n0)
    (-((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0)) η

theorem preparedPotential_continuous {P : Parameters} (S : PreparedCurve P)
    {η : ℝ} (hη : 0 < η) : Continuous (preparedPotential S η) := by
  exact continuous_correctedPotential ((S.integrals.g_cont 0).sub (S.integrals.g_cont 2)) hη

theorem preparedPotential_real {P : Parameters} (S : PreparedCurve P) {x η : ℝ}
    (h0 : x ≠ 0) (h1 : x ≠ 1) (hη0 : η ≤ ‖(x : ℂ)‖)
    (hη1 : η ≤ ‖(x : ℂ)-1‖) :
    preparedPotential S η x = rowPotential S x := by
  have hx1 : x-1 ≠ 0 := sub_ne_zero.mpr h1
  have he : 1-1/x = (x-1)/x := by field_simp
  have hl : Real.log |1-1/x| = Real.log |x-1|-Real.log |x| := by
    rw [he,abs_div,Real.log_div (abs_ne_zero.mpr hx1) (abs_ne_zero.mpr h0)]
  unfold preparedPotential correctedPotential
  rw [upperFold_eq (by simp : 0 ≤ (x : ℂ).im),regularizedLogNorm_eq hη1,
    regularizedLogNorm_eq hη0,Beta.sqUpper_eq_sq (by simp : 0 ≤ (x : ℂ).im)]
  change (S.g 0 x-S.g 2 x).re + -(P.g0/P.n0)*Real.log ‖Beta.z₂ x‖ +
    (P.h0/P.n0)*Real.log ‖(x : ℂ)-1‖ +
    (-((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0))*Real.log ‖(x : ℂ)‖ = _
  rw [show (x : ℂ)-1 = ((x-1 : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  unfold rowPotential
  rw [hl]
  push_cast
  ring

theorem preparedPotential_derivative {P : Parameters} (S : PreparedCurve P)
    {γ : ℝ → ℂ} {v : ℂ} {s η : ℝ} (hd : HasDerivAt γ v s)
    (hu : 0 < (γ s).im) (hη : 0 < η)
    (h0 : η < ‖γ s‖) (h1 : η < ‖γ s-1‖) :
    HasDerivAt (fun r => preparedPotential S η (γ r))
      (v*(S.y 0 (γ s)-S.y 2 (γ s))).re s := by
  unfold preparedPotential
  apply hasDerivAt_correctedPotential_line (Y := fun z => S.y 0 z-S.y 2 z) hd hu hη h0 h1
  have hh := (S.integrals.g_deriv 0 (γ s) hu).sub (S.integrals.g_deriv 2 (γ s) hu)
  convert hh using 1
  simp only [correctedSheet,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Beta.sqUpper_eq_sq hu.le]
  push_cast
  ring

#print axioms preparedPotential_real
#print axioms preparedPotential_derivative
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
