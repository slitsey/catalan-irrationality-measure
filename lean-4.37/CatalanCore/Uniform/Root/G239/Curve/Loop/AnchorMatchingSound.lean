module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointRawSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.AnchorMatchingChecks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.AnchorInputValid
public import CatalanCore.Uniform.Root.G239.Curve.Loop.NodeCentreBound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootChecks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootConditions
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.HalfEnclosures
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem complexPair_norm_le (v : ℤ×ℤ) : ‖KernelPoint.complexPair v‖≤(pairL1 v:ℝ) := by
  have hh := norm_add_le (v.1:ℂ) ((v.2:ℂ)*Complex.I)
  simpa [KernelPoint.complexPair,pairL1,norm_mul,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs] using hh

theorem one_add_two_I_inverse : (1+Complex.I*2 : ℂ)⁻¹=(1-Complex.I*2)/5 := by
  apply Complex.ext <;> norm_num [Complex.inv_re,Complex.inv_im,Complex.normSq_apply]

namespace G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic

theorem anchor_difference_zero :
    nodeYwCentre-(1/2:ℂ)*G239.zeroApprox 0-halfRootCentre 0=
      KernelPoint.complexPair anchorDifferenceNumerators.1/(580*(unitScale:ℂ)) := by
  have hU := inputFunction_endpoint unitU (rootCheck_valid zeroRoot_checked).1 rfl true
  have hH := inputFunction_endpoint H0.approximation half_inputs_valid.1 rfl false
  simp only [Bool.false_eq_true,ite_false,ite_true] at hU hH
  change nodeYwCentre-(1/2:ℂ)*inputFunction unitU 0-
    (-(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)/(1/2+Complex.I)+inputFunction H0.approximation 1)=_
  rw [hU,hH]
  have hS : (unitScale:ℂ)≠0 := by exact_mod_cast (ne_of_gt unitScale_pos)
  dsimp only [nodeYwCentre,anchorDifferenceNumerators,KernelPoint.complexPair]
  norm_num [AlgebraicData.a1,CatalanCore.GNV.g239]
  push_cast
  field_simp [hS]
  simp only [div_eq_mul_inv,one_add_two_I_inverse]
  ring

theorem anchor_difference_three :
    nodeYwCentre-(1/2:ℂ)*G239.threeApprox 0-halfRootCentre 3=
      KernelPoint.complexPair anchorDifferenceNumerators.2/(580*(unitScale:ℂ)) := by
  have hU := inputFunction_endpoint threeU (rootCheck_valid threeRoot_checked).1 rfl true
  have h0 := inputFunction_endpoint H0.approximation half_inputs_valid.1 rfl false
  have h1 := inputFunction_endpoint H1.approximation half_inputs_valid.2.1 rfl false
  have h2 := inputFunction_endpoint H2.approximation half_inputs_valid.2.2 rfl false
  simp only [Bool.false_eq_true,ite_false,ite_true] at hU h0 h1 h2
  change nodeYwCentre-(1/2:ℂ)*inputFunction threeU 0-
    (((AlgebraicData.a2 CatalanCore.GNV.g239-AlgebraicData.b2 CatalanCore.GNV.g239:ℝ):ℂ)/(1/2-1)-
      ((2*AlgebraicData.a3 CatalanCore.GNV.g239+AlgebraicData.b1 CatalanCore.GNV.g239:ℝ):ℂ)/(1/2)-
      (-(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)/(1/2+Complex.I)+inputFunction H0.approximation 1)-
      (-(AlgebraicData.beta CatalanCore.GNV.g239:ℂ)/(1/2+Complex.I)+inputFunction H1.approximation 1)-
      inputFunction H2.approximation 1)=_
  rw [hU,h0,h1,h2]
  have hS : (unitScale:ℂ)≠0 := by exact_mod_cast (ne_of_gt unitScale_pos)
  dsimp only [nodeYwCentre,anchorDifferenceNumerators,KernelPoint.complexPair]
  norm_num [AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.beta,
    AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
  push_cast
  field_simp [hS]
  simp only [div_eq_mul_inv,one_add_two_I_inverse]
  ring

theorem checked_anchor_numerator_bound (v : ℤ×ℤ)
    (h : 1000000*pairL1 v≤580*unitScale) :
    ‖KernelPoint.complexPair v/(580*(unitScale:ℂ))‖≤1/1000000 := by
  have hs : (0:ℝ)<unitScale := by exact_mod_cast unitScale_pos
  rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<580*(unitScale:ℝ))).mpr
  have hc : (1000000:ℝ)*(pairL1 v:ℝ)≤580*(unitScale:ℝ) := by exact_mod_cast h
  have hn := complexPair_norm_le v
  nlinarith

theorem anchor_centres_match :
    ‖nodeYwCentre-(1/2:ℂ)*G239.zeroApprox 0-halfRootCentre 0‖≤1/1000000 ∧
    ‖nodeYwCentre-(1/2:ℂ)*G239.threeApprox 0-halfRootCentre 3‖≤1/1000000 := by
  rw [anchor_difference_zero,anchor_difference_three]
  exact ⟨checked_anchor_numerator_bound _ anchor_matching_checked.1,
    checked_anchor_numerator_bound _ anchor_matching_checked.2⟩

#print axioms anchor_centres_match
end G239
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
