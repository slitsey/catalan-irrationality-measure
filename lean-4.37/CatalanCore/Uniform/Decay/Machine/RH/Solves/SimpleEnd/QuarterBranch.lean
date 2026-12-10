module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Branch

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

def branchHalf (lower : Bool) : Mat2 :=
  if lower then !![exp ((Real.pi : ℂ)/4*I), 0; 0, exp (-((Real.pi : ℂ)/4*I))]
  else !![exp (-((Real.pi : ℂ)/4*I)), 0; 0, exp ((Real.pi : ℂ)/4*I)]

theorem cpow_via_neg (lower : Bool) {z : ℂ}
    (hside : if lower then z.im < 0 else 0 < z.im) (p : ℂ) :
    z ^ p = (-z) ^ p * exp ((if lower then -(Real.pi : ℂ) else (Real.pi : ℂ))*I*p) := by
  have hz0 : z ≠ 0 := by intro h; cases lower <;> simpa [h] using hside
  have hl : log z = log (-z) + (if lower then -(Real.pi : ℂ) else (Real.pi : ℂ))*I := by
    cases lower
    · apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hside]
    · apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hside]
  rw [Complex.cpow_def_of_ne_zero hz0, hl, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hz0)]

theorem quarterGauge_via_neg (lower : Bool) {z : ℂ}
    (hside : if lower then z.im < 0 else 0 < z.im) :
    quarterGauge z = quarterGauge (-z) * branchHalf lower := by
  have h₁ : z ^ (-1/4 : ℂ) = (-z) ^ (-1/4 : ℂ) *
      (if lower then exp ((Real.pi : ℂ)/4*I) else exp (-((Real.pi : ℂ)/4*I))) := by
    rw [cpow_via_neg lower hside]
    cases lower <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> congr 1 <;> ring
  have h₂ : z ^ (1/4 : ℂ) = (-z) ^ (1/4 : ℂ) *
      (if lower then exp (-((Real.pi : ℂ)/4*I)) else exp ((Real.pi : ℂ)/4*I)) := by
    rw [cpow_via_neg lower hside]
    cases lower <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> congr 1 <;> congr 1 <;> ring
  simp only [one_div] at h₂
  cases lower <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [quarterGauge, branchHalf, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]

theorem branchHalf_connection (right : Bool) :
    branchHalf right = branchHalf (!right) * quarterTurn right := by
  have h₁ : exp (-((Real.pi : ℂ)/4*I))*I = exp ((Real.pi : ℂ)/4*I) := by
    calc
      _ = exp (-((Real.pi : ℂ)/4*I))*exp ((Real.pi : ℂ)/2*I) := by rw [Complex.exp_pi_div_two_mul_I]
      _ = _ := by rw [← Complex.exp_add]; congr 1; ring
  have h₂ : exp ((Real.pi : ℂ)/4*I)*(-I) = exp (-((Real.pi : ℂ)/4*I)) := by
    rw [← h₁, mul_assoc]
    simp
  cases right <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [branchHalf, quarterTurn, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
