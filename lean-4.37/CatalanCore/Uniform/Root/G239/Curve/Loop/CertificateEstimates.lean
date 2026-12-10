module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PolynomialInputs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set

theorem active_certificate_residual (t : NodeParameter) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ‖(CatalanCore.GNV.g239.n0:ℝ)*
      ((((s-1/2:ℝ):ℂ)*((inputPolynomial unitU).eval (s:ℂ)-(inputPolynomial threeU).eval (s:ℂ))*
        cubicDerivative (familyData t).w s).re)-activeCertificate.derivative.eval s‖≤32*|s-1/2| := by
  rw [inputPolynomial_eval,inputPolynomial_eval,activeCertificate_derivative,Real.norm_eq_abs]
  change |(CatalanCore.GNV.g239.n0:ℝ)*
      ((((s-1/2:ℝ):ℂ)*(zeroApprox s-threeApprox s)*cubicDerivative (familyData t).w s).re)-
        (-4*(2*(s-1/2)*activeHeight s+(s-1/2)^2*deriv activeHeight s))|≤_
  let F := 58*((zeroApprox s-threeApprox s)*cubicDerivative (familyData t).w s).re+
    2*activeHeight s+(s-1/2)*deriv activeHeight s
  have hF : |F|≤8 := (family_height_residuals t s hs).1
  have he : (CatalanCore.GNV.g239.n0:ℝ)*
      ((((s-1/2:ℝ):ℂ)*(zeroApprox s-threeApprox s)*cubicDerivative (familyData t).w s).re)-
        (-4*(2*(s-1/2)*activeHeight s+(s-1/2)^2*deriv activeHeight s))=4*(s-1/2)*F := by
    dsimp only [F]
    norm_num [CatalanCore.GNV.g239,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]
  calc
    |4*(s-1/2)*F|=(4*|s-1/2|)*|F| := by rw [abs_mul,abs_mul]; norm_num
    _≤(4*|s-1/2|)*8 := mul_le_mul_of_nonneg_left hF (by positivity)
    _=32*|s-1/2| := by ring

theorem inactive_certificate_residual (t : NodeParameter) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ‖(CatalanCore.GNV.g239.n0:ℝ)*
      (((inputPolynomial oneU).eval (s:ℂ)-(familyData t).yw-
        ((s-1/2:ℝ):ℂ)*(inputPolynomial threeU).eval (s:ℂ))*cubicDerivative (familyData t).w s).re-
      inactiveCertificate.derivative.eval s‖≤4 := by
  rw [inputPolynomial_eval,inputPolynomial_eval,inactiveCertificate_derivative,Real.norm_eq_abs]
  change |(CatalanCore.GNV.g239.n0:ℝ)*
      ((oneApprox s-(familyData t).yw-((s-1/2:ℝ):ℂ)*threeApprox s)*cubicDerivative (familyData t).w s).re-
        (-4*deriv inactiveHeight s)|≤4
  have hh := (family_height_residuals t s hs).2
  have he : (CatalanCore.GNV.g239.n0:ℝ)*
      ((oneApprox s-(familyData t).yw-((s-1/2:ℝ):ℂ)*threeApprox s)*cubicDerivative (familyData t).w s).re-
        (-4*deriv inactiveHeight s)=4*(58*
          ((oneApprox s-(familyData t).yw-((s-1/2:ℝ):ℂ)*threeApprox s)*cubicDerivative (familyData t).w s).re+
          deriv inactiveHeight s) := by norm_num [CatalanCore.GNV.g239]; ring
  rw [he,abs_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith

theorem active_certificate_sign (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    activeCertificate.eval s+(((CatalanCore.GNV.g239.n0:ℝ)*(1/1000+1/1000)*16+32)/2)*(s-1/2)^2≤0 := by
  rw [activeCertificate_eval]
  have hq := (height_input_bounds.1 s hs).1
  have he : (((CatalanCore.GNV.g239.n0:ℝ)*(1/1000+1/1000)*16+32)/2)=(2464/125:ℝ) := by
    norm_num [CatalanCore.GNV.g239]
  rw [he]
  calc
    -4*(s-1/2)^2*activeHeight s+(2464/125)*(s-1/2)^2=
      (-4*activeHeight s+2464/125)*(s-1/2)^2 := by ring
    _≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem inactive_certificate_sign (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    inactiveCertificate.eval s+((CatalanCore.GNV.g239.n0:ℝ)*(1/10000+1/1000)*16+4)≤0 := by
  rw [inactiveCertificate_eval]
  have hq := (height_input_bounds.1 s hs).2
  norm_num [CatalanCore.GNV.g239]
  linarith

theorem active_certificate_anchor : activeCertificate.eval (1/2)=0 := by
  rw [activeCertificate_eval]
  norm_num

theorem inactive_certificate_anchor {A B : ℝ} (hgap : A-B≤-65.6) :
    A-B ≤ inactiveCertificate.eval (1/2) := by
  rw [inactiveCertificate_eval]
  have hq := height_input_bounds.2
  linarith

#print axioms active_certificate_residual
#print axioms active_certificate_sign
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
