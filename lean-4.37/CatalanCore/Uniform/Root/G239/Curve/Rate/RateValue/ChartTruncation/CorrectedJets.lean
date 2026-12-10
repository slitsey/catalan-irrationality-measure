module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedModel

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData

noncomputable def correctedSlope (P : Parameters) : ℂ :=
  1+(b1 P : ℂ)-Complex.I*((b1 P : ℂ)+(b2 P : ℂ))-Complex.I*(beta P : ℂ)

theorem correctedB_top : correctedB.coeff 2=1 := by
  have he : correctedB=X^2-X := by unfold correctedB; ring
  rw [he]
  norm_num [coeff_X]

theorem correctedB_next : nextAt correctedB 2= -1 := by
  have he : correctedB=X^2-X := by unfold correctedB; ring
  rw [he]
  simp [nextAt]

theorem correctedS_expanded {P : Parameters} (d : AlgebraicData P) :
    correctedS d=C ((b1 P : ℂ)*Complex.I)+
      C (1+(b1 P : ℂ)-Complex.I*((b1 P : ℂ)+(b2 P : ℂ)))*X+
      C (-(beta P : ℂ))*X^2 := by
  unfold correctedS correctedB correctedZi
  simp only [beta,Complex.ofReal_add,Complex.ofReal_one,map_add,map_sub,map_mul,map_neg,map_one]
  ring

theorem correctedS_degree {P : Parameters} (d : AlgebraicData P) : (correctedS d).natDegree ≤ 2 := by
  rw [correctedS_expanded]
  compute_degree

theorem correctedS_top {P : Parameters} (d : AlgebraicData P) :
    (correctedS d).coeff 2= -(beta P : ℂ) := by
  rw [correctedS_expanded]
  norm_num only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X,
    ite_true,ite_false,add_zero,zero_add]

theorem correctedS_next {P : Parameters} (d : AlgebraicData P) :
    nextAt (correctedS d) 2=1+(b1 P : ℂ)-Complex.I*((b1 P : ℂ)+(b2 P : ℂ)) := by
  rw [correctedS_expanded]
  norm_num only [nextAt,Nat.reduceSub,coeff_add,coeff_C,coeff_C_mul_X_pow,
    coeff_C_mul_X,ite_true,ite_false,add_zero,zero_add]

theorem correctedR_top {P : Parameters} (d : AlgebraicData P) :
    (correctedR d).coeff 3= -(beta P : ℂ) := by
  unfold correctedR
  have hh := coeff_mul_add_eq_of_natDegree_le
    (by simp [correctedZi] : correctedZi.natDegree ≤ 1) (correctedS_degree d)
  change (correctedZi*correctedS d).coeff (1+2)=_
  rw [hh,correctedS_top]
  simp [correctedZi]

theorem correctedR_next {P : Parameters} (d : AlgebraicData P) :
    nextAt (correctedR d) 3=correctedSlope P := by
  unfold correctedR
  change nextAt (correctedZi*correctedS d) (1+2)=_
  rw [nextAt_mul (by simp [correctedZi] : correctedZi.natDegree ≤ 1) (correctedS_degree d),
    correctedS_top,correctedS_next]
  simp [correctedZi,nextAt,correctedSlope] <;> ring

theorem correctedD_top : correctedD.coeff 4=1 := by
  unfold correctedD
  change (correctedB*correctedZi^2).coeff (2+2)=1
  rw [coeff_mul_add_eq_of_natDegree_le correctedB_degree.le
    (by simpa [correctedZi] using (linear_power_degree Complex.I 2).le),correctedB_top]
  simpa only [correctedZi,one_mul] using linear_power_top Complex.I 2

theorem correctedD_next : nextAt correctedD 4=2*Complex.I-1 := by
  unfold correctedD
  change nextAt (correctedB*correctedZi^2) (2+2)=_
  rw [nextAt_mul correctedB_degree.le
    (by simpa [correctedZi] using (linear_power_degree Complex.I 2).le),
    correctedB_top,correctedB_next]
  rw [nextAt_pow correctedZi 1 2 (by simp [correctedZi])]
  have hh : (correctedZi^2).coeff 2=1 := by simpa [correctedZi] using linear_power_top Complex.I 2
  rw [hh]
  simp [correctedZi,nextAt] <;> ring

#print axioms correctedR_next
#print axioms correctedD_next

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
