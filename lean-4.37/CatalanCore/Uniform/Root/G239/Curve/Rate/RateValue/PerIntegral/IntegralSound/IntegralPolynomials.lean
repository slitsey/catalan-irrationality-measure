module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.ResidualMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.JetTail
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.UnitIntegralChecks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WeightMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeCurve
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def rateCentreCurve (i : Fin 9) (s : ℝ) : ℂ :=
  physicalWeight (5/4) (ratePathPower i) s*
    (inputFunction (rateUnitInput i) s-rateResidualCurve i (fun _ => 0) s)
noncomputable def rateDirectionCurve (i : Fin 9) (s : ℝ) : ℂ :=
  physicalWeight (5/4) (ratePathPower i) s*
    (-(rateResidualCurve i (Pi.single 0 1) s-rateResidualCurve i (fun _ => 0) s))
noncomputable def rateCircleWeight (i : Fin 9) (z : ℂ) : ℂ :=
  -Complex.I*(ratePathPower i:ℂ)*(5/4:ℂ)*
    (((z+z⁻¹)/4+1/2)^(ratePathPower i-1)*(1-((z+z⁻¹)/4+1/2))^(ratePathPower i-1))

theorem rateCentreCurve_continuous (i : Fin 9) : Continuous (rateCentreCurve i) :=
  (physicalWeight_continuous _ _).mul
    (((Packed.kernelFunction_continuous _ 0 1).div_const _).sub (rateResidualCurve_continuous i _))
theorem rateDirectionCurve_continuous (i : Fin 9) : Continuous (rateDirectionCurve i) :=
  (physicalWeight_continuous _ _).mul
    (((rateResidualCurve_continuous i _).sub (rateResidualCurve_continuous i _)).neg)

theorem rateCircleWeight_coordinate (i : Fin 9) (s : ℝ) (z : ℂ)
    (he : (s:ℂ)=1/2+(z+z⁻¹)/4) :
    rateCircleWeight i z=physicalWeight (5/4) (ratePathPower i) s := by
  have hh : (z+z⁻¹)/4+1/2=(s:ℂ) := by rw [he]; ring
  simp only [rateCircleWeight,hh,physicalWeight,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem rateResidual_checked (i : Fin 9) :
    Arithmetic.jetCheck unitBases 2048 (rateResidualJet i) (rateUnitThresholds i).residual=true := by
  have h := rateUnit_checked i
  simp only [Arithmetic.unitCheck,Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.2

theorem rate_polynomial_integral_bounds (i : Fin 9) :
    (rateCentreLower i ≤ (∫ s in (0:ℝ)..1, (rateCentreCurve i s).re) ∧
      (∫ s in (0:ℝ)..1, (rateCentreCurve i s).re) ≤ rateCentreUpper i) ∧
    (rateDirectionLower i ≤ (∫ s in (0:ℝ)..1, (rateDirectionCurve i s).re) ∧
      (∫ s in (0:ℝ)..1, (rateDirectionCurve i s).re) ≤ rateDirectionUpper i) := by
  obtain ⟨hU,hJ⟩ := unitCheck_valid (rateUnit_checked i)
  let hp := (rateResidual_model i).some
  have hr := jetCheck_remainder_zero (rateResidual_checked i)
  have hc := zero_remainder_centre_realizes hp hr
  have hfirst := zero_remainder_first_realizes hp hr (0:Fin 4)
  have hefirst : (rateResidualJet i).first.getD 0 (Poly.constant (0,0))=hp.firstPoly 0 := by
    rw [hp.first_eq]
    simp only [List.ofFn_succ,List.getD_cons_zero]
  have hw : Realizes unitBases 2048 (Arithmetic.integralWeight unitBases 2048 rateUnitHeight (ratePathPower i))
      (rateCircleWeight i) := integralWeight_realizes rateUnitHeight_realizes
        (by decide) (by decide) (by decide) (by decide) rfl _
  have hinput := realizes_input unitBases 2048 (rateUnitInput i) ⟨1,0,0,1⟩ (by decide) hU
  have hcentre := ((hinput.add (by decide) (by decide) (by decide) (by decide) hc.neg).mul hw)
  have hmain := hfirst.neg.mul hw
  have hchecks := Arithmetic.unitCheck_integral_checks (rateUnit_checked i)
  dsimp only at hchecks
  have hmaincheck := hchecks.2
  change Whole.boundsCheck unitBases 2048 unitScale
    (((rateResidualJet i).first.getD 0 (Poly.constant (0,0))).neg.mul
      (Arithmetic.integralWeight unitBases 2048 rateUnitHeight (ratePathPower i))) _ _ _=true at hmaincheck
  rw [hefirst] at hmaincheck
  constructor
  · apply Whole.boundsCheck_realCurve hcentre unitScale_pos
      (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) hchecks.1
    intro s hs z hz he
    have hcoord : (z+z⁻¹)/4=((s-1/2:ℝ):ℂ) := by push_cast; rw [he]; ring
    have hi := chartInput_coordinate _ hU (rateUnit_bits i).1 s z hz hcoord
    change (chartInput unitBases (rateUnitInput i) z-rateResidualFunction i (fun _ => 0) z)*rateCircleWeight i z=_
    rw [hi,rateResidual_coordinate i _ s z hz hcoord,rateCircleWeight_coordinate i s z he]
    exact mul_comm _ _
  · apply Whole.boundsCheck_realCurve hmain unitScale_pos
      (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) hmaincheck
    intro s hs z hz he
    have hcoord : (z+z⁻¹)/4=((s-1/2:ℝ):ℂ) := by push_cast; rw [he]; ring
    change (-(rateResidualFunction i (Pi.single 0 1) z-rateResidualFunction i (fun _ => 0) z))*rateCircleWeight i z=_
    rw [rateResidual_coordinate i _ s z hz hcoord,rateResidual_coordinate i _ s z hz hcoord,
      rateCircleWeight_coordinate i s z he]
    exact mul_comm _ _

#print axioms rate_polynomial_integral_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
