module

public import CatalanCore.Uniform.Root.G239.Curve.InfinityReciprocal
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantDegreeBound

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

noncomputable def infinityDiscriminant {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  quarticDiscriminant infinityTLeading (infinityTCubic P) d.infinityTQuadratic
    d.infinityTLinear d.infinityTConstant

theorem physicalDiscriminant_reflect {P : Parameters} (d : AlgebraicData P) :
    Polynomial.reflect 30 d.physicalDiscriminant=d.infinityDiscriminant := by
  unfold physicalDiscriminant infinityDiscriminant
  rw [quarticDiscriminant_reflect _ _ _ _ _
    (by unfold leadingTPolynomial; compute_degree)
    (by unfold cubicTPolynomial; compute_degree)
    (by unfold quadraticTPolynomial N2Polynomial; compute_degree)
    (by unfold N3Polynomial; compute_degree)
    (by unfold N4Polynomial; compute_degree!),
    leadingT_reflect,cubicT_reflect,quadraticT_reflect,linearT_reflect,constantT_reflect]

theorem infinityDiscriminant_node {P : Parameters} (d : AlgebraicData P) (hn : 0<P.n0) :
    d.infinityDiscriminant.eval 0=0 ∧ d.infinityDiscriminant.derivative.eval 0=0 := by
  let y : ℂ := -(beta P : ℂ)
  have hr : ((a2 P-b2 P-(2*a3 P+b1 P) : ℝ) : ℂ)=
      -((a1 P : ℝ) : ℂ)-2*((beta P : ℝ) : ℂ) := by
    exact_mod_cast infinityCoefficient_relation P hn
  have h : infinityTLeading.eval 0*y^4+(infinityTCubic P).eval 0*y^3+
      d.infinityTQuadratic.eval 0*y^2+d.infinityTLinear.eval 0*y+d.infinityTConstant.eval 0=0 := by
    norm_num [infinityTLeading,infinityTCubic,infinityTQuadratic,infinityTLinear,infinityTConstant,y,A3,B4]
    push_cast at hr ⊢
    linear_combination (beta P : ℂ)^3*hr
  have hy : 4*infinityTLeading.eval 0*y^3+3*(infinityTCubic P).eval 0*y^2+
      2*d.infinityTQuadratic.eval 0*y+d.infinityTLinear.eval 0=0 := by
    norm_num [infinityTLeading,infinityTCubic,infinityTQuadratic,infinityTLinear,y,A3,B4]
    push_cast at hr ⊢
    linear_combination -3*(beta P : ℂ)^2*hr
  have ht : infinityTLeading.derivative.eval 0*y^4+(infinityTCubic P).derivative.eval 0*y^3+
      d.infinityTQuadratic.derivative.eval 0*y^2+d.infinityTLinear.derivative.eval 0*y+
      d.infinityTConstant.derivative.eval 0=0 := by
    simp only [infinityTLeading,infinityTCubic,infinityTQuadratic,infinityTLinear,infinityTConstant,
      Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
      Polynomial.derivative_pow,Polynomial.derivative_C,Polynomial.derivative_X,
      Polynomial.derivative_one,Polynomial.derivative_neg,
      Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_neg,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,
      Polynomial.eval_zero,Nat.cast_ofNat,Nat.reduceSub,zero_mul,mul_zero,zero_add,add_zero,
      sub_zero,pow_zero,pow_one,one_mul,mul_one]
    norm_num [y,C2,A3,B4]
    push_cast at hr ⊢
    linear_combination -2*(beta P : ℂ)^3*hr
  constructor
  · have hh := quarticDiscriminant_zero_of_double (infinityTLeading.eval 0)
      ((infinityTCubic P).eval 0) (d.infinityTQuadratic.eval 0)
      (d.infinityTLinear.eval 0) (d.infinityTConstant.eval 0) y h hy
    simpa only [infinityDiscriminant,quarticDiscriminant,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_natCast,
      Polynomial.eval_ofNat] using hh
  · exact quarticDiscriminant_derivative_zero_of_node infinityTLeading (infinityTCubic P)
      d.infinityTQuadratic d.infinityTLinear d.infinityTConstant y 0 h hy ht

theorem physicalDiscriminant_degree {P : Parameters} (d : AlgebraicData P) (hn : 0<P.n0) :
    d.physicalDiscriminant.natDegree≤28 := by
  have hdeg : d.physicalDiscriminant.natDegree≤30 :=
    quarticDiscriminant_degree_bound _ _ _ _ _
      (by unfold leadingTPolynomial; compute_degree)
      (by unfold cubicTPolynomial; compute_degree)
      (by unfold quadraticTPolynomial N2Polynomial; compute_degree)
      (by unfold N3Polynomial; compute_degree)
      (by unfold N4Polynomial; compute_degree!)
  obtain ⟨h0,h1⟩ := infinityDiscriminant_node d hn
  apply degree_le28_of_reflect_node _ hdeg
  · simpa only [physicalDiscriminant_reflect] using h0
  · simpa only [physicalDiscriminant_reflect] using h1

theorem deltaPolynomial_degree_structural {P : Parameters} (d : AlgebraicData P) (hn : 0<P.n0) :
    d.deltaPolynomial.natDegree≤15 := by
  by_cases hz : d.deltaPolynomial=0
  · simp [hz]
  have hf : (X^6*(X-1)^6*(X+1) : ℂ[X]).natDegree=13 := by compute_degree!
  have hfn : (X^6*(X-1)^6*(X+1) : ℂ[X])≠0 := by
    intro hh
    norm_num [hh] at hf
  have hd := physicalDiscriminant_degree d hn
  rw [physicalDiscriminant_factor,Polynomial.natDegree_mul hfn hz,hf] at hd
  omega

#print axioms deltaPolynomial_degree_structural

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
