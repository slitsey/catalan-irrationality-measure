module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.BandPotential
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem period_eq_fixed_path {P : Parameters} (S : PreparedCurve P) {a b : ℝ}
    (ha : a ∈ S.ends.interval 1) (hb : b ∈ S.ends.interval 7)
    (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (γ s).im)
    (hs : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (h0 : γ 0 = (a : ℂ)) (h1 : γ 1 = (b : ℂ))
    (hi : IntervalIntegrable (fun s => γ' s *
      (correctedSheet P S.y 0 (γ s)-correctedSheet P S.y 2 (γ s))) volume 0 1) :
    S.period = regularizer P b-regularizer P a-
      (∫ s in (0 : ℝ)..1, γ' s *
        (correctedSheet P S.y 0 (γ s)-correctedSheet P S.y 2 (γ s))).re := by
  have hcont : ContinuousOn (fun s => S.g 0 (γ s)-S.g 2 (γ s)) (Icc 0 1) :=
    ((S.integrals.g_cont 0).sub (S.integrals.g_cont 2)).comp hc hu
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => S.g 0 (γ s)-S.g 2 (γ s))
      (γ' s*(correctedSheet P S.y 0 (γ s)-correctedSheet P S.y 2 (γ s))) s := by
    intro s hss
    have hh := (S.integrals.g_deriv 0 (γ s) (hs s hss)).sub
      (S.integrals.g_deriv 2 (γ s) (hs s hss))
    simpa only [correctedSheet, Pi.sub_def, Function.comp_def, smul_eq_mul] using hh.scomp s (hd s hss)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1) hcont hder hi
  rw [h0,h1] at hint
  have hl := left_row_potential_zero S ha
  have hr := period_eq_neg_right_potential S hb
  rw [hint,hr]
  dsimp [rowPotential,regularizer] at hl ⊢
  linarith
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

