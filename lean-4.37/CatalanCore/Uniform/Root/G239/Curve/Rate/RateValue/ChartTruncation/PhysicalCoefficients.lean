module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.OrdinaryBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData

noncomputable def physicalExpanded {P : Parameters} (d : AlgebraicData P) : Fin 5 → ℂ[X] :=
  let a : ℂ := A0 P
  let b : ℂ := d.A1
  let c : ℂ := d.v 0
  let e : ℂ := A3 P
  let u : ℂ := (a2 P-b2 P : ℝ)
  let v : ℂ := (2*a3 P+b1 P : ℝ)
  fun i => match i.val with
  | 0 => C (d.C0 : ℂ)+C (d.v 3 : ℂ)*X+C (d.C2 : ℂ)*X^2
  | 1 => C (-(B0 P : ℂ))+C (-(d.B1 : ℂ))*X+C (-(d.v 1 : ℂ))*X^2+
      C (-(d.v 2 : ℂ))*X^3+C (-(B4 P : ℂ))*X^4
  | 2 => C (-a)*X+C (a-b)*X^2+C (b-c)*X^3+C (c-e)*X^4+C e*X^5
  | 3 => C (-v)*X^2+C (2*v-u)*X^3+C u*X^4+C (u-2*v)*X^5+C (v-u)*X^6
  | _ => C (-1)*X^3+C 2*X^4+C (-2)*X^6+C 1*X^7

noncomputable def physicalTop {P : Parameters} (_d : AlgebraicData P) (i : Fin 5) : ℂ :=
  match i.val with
  | 0 => 0
  | 1 => -(B4 P : ℂ)
  | 2 => (A3 P : ℂ)
  | 3 => (((2*a3 P+b1 P : ℝ) : ℂ))-(((a2 P-b2 P : ℝ) : ℂ))
  | _ => 1

noncomputable def physicalNext {P : Parameters} (d : AlgebraicData P) (i : Fin 5) : ℂ :=
  match i.val with
  | 0 => (d.C2 : ℂ)
  | 1 => -(d.v 2 : ℂ)
  | 2 => (d.v 0 : ℂ)-(A3 P : ℂ)
  | 3 => (((a2 P-b2 P : ℝ) : ℂ))-2*(((2*a3 P+b1 P : ℝ) : ℂ))
  | _ => -2

theorem physical_coeff_expanded {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    Fields.Sheets.physicalCoefficients d i=physicalExpanded d i := by
  fin_cases i <;>
    norm_num [Fields.Sheets.physicalCoefficients,physicalExpanded,
      AlgebraicData.N2Polynomial,AlgebraicData.N3Polynomial,AlgebraicData.N4Polynomial] <;>
    try simp only [C_ofNat]
  all_goals ring

theorem physical_coeff_degree {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    (Fields.Sheets.physicalCoefficients d i).natDegree ≤ (i : ℕ)+3 := by
  rw [physical_coeff_expanded]
  fin_cases i
  all_goals apply natDegree_le_iff_coeff_eq_zero.mpr
  all_goals intro k hk
  all_goals simp only [physicalExpanded,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.val_mk,Nat.reduceAdd] at hk ⊢
  all_goals try simp only [coeff_add,coeff_sub,coeff_neg,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  all_goals (try split_ifs) <;> simp_all <;> omega

theorem physical_coeff_top {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    (Fields.Sheets.physicalCoefficients d i).coeff ((i : ℕ)+3)=physicalTop d i := by
  rw [physical_coeff_expanded]
  fin_cases i
  all_goals simp only [physicalExpanded,physicalTop,Fin.val_mk,Nat.reduceAdd,
    coeff_add,coeff_sub,coeff_neg,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C_mul,coeff_C,
    coeff_X_pow,coeff_X,one_mul]
  all_goals norm_num
  all_goals try push_cast
  all_goals ring

theorem physical_coeff_next {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    (Fields.Sheets.physicalCoefficients d i).coeff ((i : ℕ)+2)=physicalNext d i := by
  rw [physical_coeff_expanded]
  fin_cases i
  all_goals simp only [physicalExpanded,physicalNext,Fin.val_mk,Nat.reduceAdd,
    coeff_add,coeff_sub,coeff_neg,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C_mul,coeff_C,
    coeff_X_pow,coeff_X,one_mul]
  all_goals norm_num
  all_goals try push_cast
  all_goals ring

#print axioms physical_coeff_degree
#print axioms physical_coeff_top
#print axioms physical_coeff_next

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
