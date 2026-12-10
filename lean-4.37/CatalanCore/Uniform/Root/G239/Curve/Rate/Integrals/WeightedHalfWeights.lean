module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedHalfBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfWeights

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Polynomial.Chebyshev MeasureTheory

theorem weightedHalfWeight_value (right : Bool) (n : ℕ) :
    ((weightedHalfWeight right n).1 : ℝ)/((weightedHalfWeight right n).2 : ℝ)=
      (if right then (-1 : ℝ)^n else 1)*((halfWeight n).1 : ℝ)/((halfWeight n).2 : ℝ) := by
  cases right with
  | false => simp [weightedHalfWeight]
  | true =>
    by_cases ho : n%2=1
    · have hp : (-1 : ℝ)^n= -1 := (Nat.odd_iff.mpr ho).neg_one_pow
      simp [weightedHalfWeight,ho,hp]
    · have hp : (-1 : ℝ)^n=1 := (Nat.even_iff.mpr (by omega : n%2=0)).neg_one_pow
      simp [weightedHalfWeight,ho,hp]

theorem weightedHalfWeight_integral (right : Bool) (n : ℕ) :
    (∫ s in (if right then (1/2 : ℝ) else 0)..(if right then (1 : ℝ) else 1/2),
      (T ℝ (n : ℤ)).eval (2*s-1)) =
      ((weightedHalfWeight right n).1 : ℝ)/((weightedHalfWeight right n).2 : ℝ) := by
  cases right with
  | false => simpa only [Bool.false_eq_true,↓reduceIte,weightedHalfWeight,Bool.false_and] using halfWeight_integral n
  | true =>
    simp only [↓reduceIte]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ => (T ℝ (n : ℤ)).eval (2*s-1)) (a := (0 : ℝ)) (b := (1/2 : ℝ)) 1
    have he : (fun s : ℝ => (T ℝ (n : ℤ)).eval (2*(1-s)-1))=
        (fun s : ℝ => (-1 : ℝ)^n*(T ℝ (n : ℤ)).eval (2*s-1)) := by
      funext s
      rw [show 2*(1-s)-1= -(2*s-1) by ring,T_eval_neg]
      simp only [Int.cast_negOnePow_natCast]
    rw [he,intervalIntegral.integral_const_mul,halfWeight_integral] at hcomp
    rw [weightedHalfWeight_value]
    norm_num at hcomp ⊢
    simpa only [mul_div_assoc] using hcomp.symm

#print axioms weightedHalfWeight_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
