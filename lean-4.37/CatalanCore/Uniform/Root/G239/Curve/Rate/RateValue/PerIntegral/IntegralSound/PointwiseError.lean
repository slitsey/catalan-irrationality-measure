module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.IntegralPolynomials
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.IntegralSound.CorrectionError
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem rate_residual_affine_error (t : NodeParameter) (i : Fin 9) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖rateResidualCurve i (rateFamilyCoordinates t) s-rateResidualCurve i (fun _ => 0) s-
      (affineFamilyParameter t:ℂ)*(rateResidualCurve i (Pi.single 0 1) s-rateResidualCurve i (fun _ => 0) s)‖ ≤
        thresholdSum ((rateUnitThresholds i).residual.drop 2) := by
  obtain ⟨z,hz,hcoord⟩ := exists_path_coordinate s hs
  have h := jetCheck_tail_sound (rateResidual_model i).some
    (by decide) (by decide) (by decide) (by decide) (rateResidual_checked i)
    (rateFamilyCoordinates t) (rateFamilyCoordinates_bound t) z hz
  rw [rateResidual_coordinate i _ s z hz hcoord,rateResidual_coordinate i _ s z hz hcoord,
    rateResidual_coordinate i _ s z hz hcoord] at h
  exact h

theorem RatePathRoot.pointwise_integral_error {t : NodeParameter} {i : Fin 9}
    (R : RatePathRoot t i) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    |(physicalWeight (5/4) (ratePathPower i) s*R.value s).re-
      (rateCentreCurve i s).re-affineFamilyParameter t*(rateDirectionCurve i s).re| ≤
      ((5/4:ℝ)*ratePathPower i/4^(ratePathPower i-1))*
        (thresholdSum ((rateUnitThresholds i).residual.drop 2)+rateCorrectionError i) := by
  let σ := affineFamilyParameter t
  let A := rateResidualCurve i (rateFamilyCoordinates t) s
  let C := rateResidualCurve i (fun _ => 0) s
  let D := rateResidualCurve i (Pi.single 0 1) s-C
  let W := physicalWeight (5/4) (ratePathPower i) s
  let U := inputFunction (rateUnitInput i) s
  have htail : ‖A-C-(σ:ℂ)*D‖ ≤ thresholdSum ((rateUnitThresholds i).residual.drop 2) :=
    rate_residual_affine_error t i s hs
  have hcorr : ‖R.value s-U+A‖ ≤ rateCorrectionError i := R.first_correction_error s hs
  have hsum : ‖R.value s-U+C+(σ:ℂ)*D‖ ≤
      thresholdSum ((rateUnitThresholds i).residual.drop 2)+rateCorrectionError i := by
    have he : R.value s-U+C+(σ:ℂ)*D=(R.value s-U+A)-(A-C-(σ:ℂ)*D) := by ring
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  have he : (physicalWeight (5/4) (ratePathPower i) s*R.value s).re-
      (rateCentreCurve i s).re-affineFamilyParameter t*(rateDirectionCurve i s).re=
      (W*(R.value s-U+C+(σ:ℂ)*D)).re := by
    dsimp only [rateCentreCurve,rateDirectionCurve,W,U,C,D,σ]
    simp only [Complex.mul_re,Complex.sub_re,Complex.add_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.sub_im,Complex.add_im,
      Complex.neg_im,mul_zero,zero_mul,sub_zero,add_zero]
    ring
  rw [he]
  calc
    _ ≤ ‖W*(R.value s-U+C+(σ:ℂ)*D)‖ := Complex.abs_re_le_norm _
    _ = ‖W‖*‖R.value s-U+C+(σ:ℂ)*D‖ := norm_mul _ _
    _ ≤ _ := mul_le_mul (physicalWeight_norm_bound (5/4) (by norm_num) _ s hs) hsum
      (norm_nonneg _) (by positivity)

#print axioms RatePathRoot.pointwise_integral_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
