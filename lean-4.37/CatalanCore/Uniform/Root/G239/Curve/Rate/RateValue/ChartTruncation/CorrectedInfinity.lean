module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedJets
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.OrdinaryInfinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData

theorem correctedTerm_top {P : Parameters} (d : AlgebraicData P) (j r : ℕ)
    (hell : j+r<5) :
    (C (Nat.choose (j+r) j : ℂ)*physicalRows d (j+r)*
      (correctedR d)^r*correctedD^(4-(j+r))).coeff (19-3*j)=
      (Nat.choose (j+r) j : ℂ)*(physicalRows d (j+r)).coeff (j+r+3)*(-(beta P : ℂ))^r := by
  have hw : 19-3*j=(j+r+3)+r*3+(4-(j+r))*4 := by omega
  have he : C (Nat.choose (j+r) j : ℂ)*physicalRows d (j+r)*
      (correctedR d)^r*correctedD^(4-(j+r))=
      C (Nat.choose (j+r) j : ℂ)*(physicalRows d (j+r)*(correctedR d)^r*correctedD^(4-(j+r))) := by ring
  rw [he,coeff_C_mul,hw,top_three_product _ _ _ (j+r+3) 3 4 r (4-(j+r))
    (physicalRows_degree d (j+r) hell) (correctedR_degree d) correctedD_degree,
    correctedR_top,correctedD_top,one_pow,mul_one]
  ring

theorem correctedTerm_next_zero {P : Parameters} (d : AlgebraicData P) (r : ℕ) (hr : r<5) :
    (physicalRows d r*(correctedR d)^r*correctedD^(4-r)).coeff 18=
      (physicalRows d r).coeff (r+2)*(-(beta P : ℂ))^r+
      (physicalRows d r).coeff (r+3)*((r : ℂ)*(-(beta P : ℂ))^(r-1)*correctedSlope P)+
      (physicalRows d r).coeff (r+3)*(-(beta P : ℂ))^r*((4-r : ℕ) : ℂ)*(2*Complex.I-1) := by
  have hw : 19=(r+3)+r*3+(4-r)*4 := by omega
  change nextAt (physicalRows d r*(correctedR d)^r*correctedD^(4-r)) 19=_
  rw [hw,next_three_product _ _ _ (r+3) 3 4 r (4-r)
    (physicalRows_degree d r hr) (correctedR_degree d) correctedD_degree,
    correctedR_top,correctedD_top,correctedR_next,correctedD_next]
  have hn : nextAt (physicalRows d r) (r+3)=(physicalRows d r).coeff (r+2) := by simp [nextAt]
  rw [hn]
  simp only [one_pow,mul_one]
  ring

theorem correctedPolynomial_leading_zero {P : Parameters} (d : AlgebraicData P) :
    (correctedPolynomial d 0).coeff 19=(d.infinityPolynomial 0).eval (-(beta P : ℂ)) := by
  simp only [correctedPolynomial,pow_zero,one_mul]
  rw [correctedInnerPolynomial,coeff_list_sum_map,← physical_ordinary_leading_zero,
    ordinaryPolynomial_leading _ _ 0 (by decide) (physicalRows_degree d)]
  simp only [Nat.sub_zero,Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hr5 : r<5 := List.mem_range.mp hr
  have hh := correctedTerm_top d 0 r (by simpa using hr5)
  simpa only [Nat.zero_add,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero,mul_comm,mul_left_comm,mul_assoc] using hh

theorem correctedPolynomial_leading_one {P : Parameters} (d : AlgebraicData P) :
    (correctedPolynomial d 1).coeff 18=(d.infinityPolynomial 0).derivative.eval (-(beta P : ℂ)) := by
  unfold correctedPolynomial
  rw [pow_one]
  change (correctedB*correctedInnerPolynomial d 1).coeff (2+16)=_
  rw [coeff_mul_add_eq_of_natDegree_le correctedB_degree.le
    (by simpa using correctedInner_degree d 1 (by decide)),correctedB_top,one_mul,
    correctedInnerPolynomial,coeff_list_sum_map,← physical_ordinary_leading_one,
    ordinaryPolynomial_leading _ _ 1 (by decide) (physicalRows_degree d)]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hr4 : r<4 := List.mem_range.mp hr
  simpa [mul_comm,mul_left_comm,mul_assoc] using correctedTerm_top d 1 r (by omega)

theorem correctedPolynomial_next_zero {P : Parameters} (d : AlgebraicData P) :
    (correctedPolynomial d 0).coeff 18=
      deriv (fun u => (d.infinityPolynomial u).eval (-(beta P : ℂ))) 0+
      correctedSlope P*(d.infinityPolynomial 0).derivative.eval (-(beta P : ℂ))+
      (2*Complex.I-1)*(4*(d.infinityPolynomial 0).eval (-(beta P : ℂ))-
        (-(beta P : ℂ))*(d.infinityPolynomial 0).derivative.eval (-(beta P : ℂ))) := by
  have ht0 := physical_coeff_top d (0 : Fin 5)
  rw [← physicalRows_fin] at ht0
  change (physicalRows d 0).coeff 3 = _ at ht0
  have hn0 := physical_coeff_next d (0 : Fin 5)
  rw [← physicalRows_fin] at hn0
  change (physicalRows d 0).coeff 2 = _ at hn0
  have ht1 := physical_coeff_top d (1 : Fin 5)
  rw [← physicalRows_fin] at ht1
  change (physicalRows d 1).coeff 4 = _ at ht1
  have hn1 := physical_coeff_next d (1 : Fin 5)
  rw [← physicalRows_fin] at hn1
  change (physicalRows d 1).coeff 3 = _ at hn1
  have ht2 := physical_coeff_top d (2 : Fin 5)
  rw [← physicalRows_fin] at ht2
  change (physicalRows d 2).coeff 5 = _ at ht2
  have hn2 := physical_coeff_next d (2 : Fin 5)
  rw [← physicalRows_fin] at hn2
  change (physicalRows d 2).coeff 4 = _ at hn2
  have ht3 := physical_coeff_top d (3 : Fin 5)
  rw [← physicalRows_fin] at ht3
  change (physicalRows d 3).coeff 6 = _ at ht3
  have hn3 := physical_coeff_next d (3 : Fin 5)
  rw [← physicalRows_fin] at hn3
  change (physicalRows d 3).coeff 5 = _ at hn3
  have ht4 := physical_coeff_top d (4 : Fin 5)
  rw [← physicalRows_fin] at ht4
  change (physicalRows d 4).coeff 7 = _ at ht4
  have hn4 := physical_coeff_next d (4 : Fin 5)
  rw [← physicalRows_fin] at hn4
  change (physicalRows d 4).coeff 6 = _ at hn4
  norm_num only at ht0 ht1 ht2 ht3 ht4 hn0 hn1 hn2 hn3 hn4
  simp only [correctedPolynomial,pow_zero,one_mul]
  rw [correctedInnerPolynomial,coeff_list_sum_map]
  simp only [Nat.sub_zero,Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,C_1,one_mul]
  trans ((List.range 5).map (fun r =>
    (physicalRows d r).coeff (r+2)*(-(beta P : ℂ))^r+
      (physicalRows d r).coeff (r+3)*((r : ℂ)*(-(beta P : ℂ))^(r-1)*correctedSlope P)+
      (physicalRows d r).coeff (r+3)*(-(beta P : ℂ))^r*((4-r : ℕ) : ℂ)*(2*Complex.I-1))).sum
  · congr 1
    apply List.map_congr_left
    intro r hr
    exact correctedTerm_next_zero d r (List.mem_range.mp hr)
  · simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,Nat.add_zero]
    rw [ht0,ht1,ht2,ht3,ht4,hn0,hn1,hn2,hn3,hn4,
      Fields.Sheets.infinity_parameter_quartic,Fields.Sheets.infinity_slice_quartic,
      Fields.Sheets.infinity_derivative_quartic]
    norm_num [Fields.Sheets.infinityCoefficients,physicalTop,physicalNext,
      derivative_add,derivative_sub,derivative_mul,derivative_pow]
    ring

#print axioms correctedPolynomial_next_zero

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
