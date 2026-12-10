module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedModel
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ResidueValues

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData

noncomputable def correctedH {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  correctedB*d.N4Polynomial*correctedZi^8-d.N3Polynomial*correctedR d*correctedZi^6+
    d.N2Polynomial*(correctedR d)^2*correctedZi^4+
    correctedH3 d*(correctedR d)^3*correctedZi^2+(X+1)*(correctedR d)^4

theorem corrected_zero_factor {P : Parameters} (d : AlgebraicData P) :
    correctedPolynomial d 0=correctedB^3*correctedH d := by
  have hf0 := physical_coeff_factored d (0 : Fin 5)
  rw [← physicalRows_fin] at hf0
  have hf1 := physical_coeff_factored d (1 : Fin 5)
  rw [← physicalRows_fin] at hf1
  have hf2 := physical_coeff_factored d (2 : Fin 5)
  rw [← physicalRows_fin] at hf2
  have hf3 := physical_coeff_factored d (3 : Fin 5)
  rw [← physicalRows_fin] at hf3
  have hf4 := physical_coeff_factored d (4 : Fin 5)
  rw [← physicalRows_fin] at hf4
  norm_num at hf0 hf1 hf2 hf3 hf4
  unfold correctedPolynomial correctedInnerPolynomial
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
  rw [hf0,hf1,hf2,hf3,hf4]
  all_goals unfold correctedD correctedH
  all_goals norm_num [Nat.choose,C_ofNat] <;> ring

theorem correctedH_eval_zero {P : Parameters} (d : AlgebraicData P) :
    (correctedH d).eval 0=0 := by
  have hr : (d.zeroPolynomial 0).eval (-(b1 P : ℂ))=0 := by
    have hh := Fields.Sheets.Marked.finite_polynomial_at_pole d false (-(b1 P : ℂ))
    simpa [Fields.Sheets.Marked.finitePolePolynomial,Fields.Sheets.Marked.finitePole] using hh
  have he : (correctedH d).eval 0= -(d.zeroPolynomial 0).eval (-(b1 P : ℂ)) := by
    norm_num [correctedH,correctedB,correctedR,correctedS,correctedZi,correctedH3,
      N2Polynomial,N3Polynomial,N4Polynomial,zeroPolynomial,N2,N3,N4]
    push_cast
    ring
    norm_num [Complex.I_sq,show Complex.I^4=(1:ℂ) by norm_num,
      show Complex.I^6=(-1:ℂ) by norm_num,show Complex.I^8=(1:ℂ) by norm_num]
    <;> ring
  rw [he,hr,neg_zero]

theorem correctedH_eval_one {P : Parameters} (d : AlgebraicData P) :
    (correctedH d).eval 1=0 := by
  have hr : (d.onePolynomial 1).eval (-(b2 P : ℂ))=0 := by
    have hh := Fields.Sheets.Marked.finite_polynomial_at_pole d true (-(b2 P : ℂ))
    simpa [Fields.Sheets.Marked.finitePolePolynomial,Fields.Sheets.Marked.finitePole] using hh
  have he : (correctedH d).eval 1=(1+Complex.I)^8*(d.onePolynomial 1).eval (-(b2 P : ℂ)) := by
    norm_num [correctedH,correctedB,correctedR,correctedS,correctedZi,correctedH3,
      N2Polynomial,N3Polynomial,N4Polynomial,onePolynomial,N2,N3,N4]
    push_cast
    ring
  rw [he,hr,mul_zero]

theorem correctedH_divisible {P : Parameters} (d : AlgebraicData P) : correctedB ∣ correctedH d := by
  have hX : (X : ℂ[X]) ∣ correctedH d := by
    apply X_dvd_iff.mpr
    simpa only [coeff_zero_eq_eval_zero] using correctedH_eval_zero d
  have hM : (X-1 : ℂ[X]) ∣ correctedH d := by
    simpa only [map_one] using (dvd_iff_isRoot.mpr (correctedH_eval_one d))
  have hcop : IsCoprime (X : ℂ[X]) (X-1) := by
    have hh := isCoprime_X_sub_C_of_isUnit_sub
      (a := (0 : ℂ)) (b := 1) (isUnit_iff_ne_zero.mpr (by norm_num))
    simpa only [map_zero,map_one,sub_zero] using hh
  exact hcop.mul_dvd hX hM

theorem correctedPolynomial_factor {P : Parameters} (d : AlgebraicData P)
    (j : ℕ) (hj : j<5) : ∃ q : ℂ[X], correctedPolynomial d j=correctedB^4*q := by
  have hf0 := physical_coeff_factored d (0 : Fin 5)
  rw [← physicalRows_fin] at hf0
  have hf1 := physical_coeff_factored d (1 : Fin 5)
  rw [← physicalRows_fin] at hf1
  have hf2 := physical_coeff_factored d (2 : Fin 5)
  rw [← physicalRows_fin] at hf2
  have hf3 := physical_coeff_factored d (3 : Fin 5)
  rw [← physicalRows_fin] at hf3
  have hf4 := physical_coeff_factored d (4 : Fin 5)
  rw [← physicalRows_fin] at hf4
  norm_num at hf0 hf1 hf2 hf3 hf4
  interval_cases j
  · obtain ⟨q,hq⟩ := correctedH_divisible d
    refine ⟨q,?_⟩
    rw [corrected_zero_factor,hq]
    ring
  · refine ⟨-d.N3Polynomial*correctedZi^6+
      2*d.N2Polynomial*correctedR d*correctedZi^4+
      3*correctedH3 d*(correctedR d)^2*correctedZi^2+4*(X+1)*(correctedR d)^3,?_⟩
    unfold correctedPolynomial correctedInnerPolynomial
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
    rw [hf1,hf2,hf3,hf4]
    all_goals unfold correctedD
    all_goals norm_num [Nat.choose,C_ofNat] <;> ring
  · refine ⟨correctedB*(d.N2Polynomial*correctedZi^4+
      3*correctedH3 d*correctedR d*correctedZi^2+6*(X+1)*(correctedR d)^2),?_⟩
    unfold correctedPolynomial correctedInnerPolynomial
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
    rw [hf2,hf3,hf4]
    all_goals unfold correctedD
    all_goals norm_num [Nat.choose,C_ofNat] <;> ring
  · refine ⟨correctedB^2*(correctedH3 d*correctedZi^2+4*(X+1)*correctedR d),?_⟩
    unfold correctedPolynomial correctedInnerPolynomial
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
    rw [hf3,hf4]
    all_goals unfold correctedD
    all_goals norm_num [Nat.choose,C_ofNat] <;> ring
  · refine ⟨correctedB^3*(X+1),?_⟩
    unfold correctedPolynomial correctedInnerPolynomial
    simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
    rw [hf4]
    all_goals norm_num [Nat.choose,C_ofNat] <;> ring

#print axioms correctedPolynomial_factor

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
