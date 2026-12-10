module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartScalarDivision
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartScalarTruncation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem horner_eval_one (p : List ℂ) : (hornerPolynomial p).eval 1=p.sum := by
  induction p with
  | nil => simp [hornerPolynomial]
  | cons a p ih => simp [hornerPolynomial,ih]

theorem one_sub_X_ne_zero : (1-X : ℂ[X]) ≠ 0 := by
  simpa only [map_one,neg_sub] using
    (neg_ne_zero.mpr (X_sub_C_ne_zero (1 : ℂ)))

theorem divideOneMinusPow_of_factor (bases : Powers) (x : ℂ) (n : ℕ)
    (p : List ℂ) (q : ℂ[X]) (hp : hornerPolynomial p=(1-X)^n*q) :
    hornerPolynomial (divideOneMinusPow (scalarOperations bases x) n p)=q := by
  induction n generalizing p with
  | zero => simpa [divideOneMinusPow] using hp
  | succ n ih =>
    have hs : p.sum=0 := by
      rw [← horner_eval_one,hp]
      simp
    have hd := scalar_divideOneMinus_of_sum_zero bases x p hs
    have hnext : hornerPolynomial (divideOneMinus (scalarOperations bases x) p)=(1-X)^n*q := by
      apply mul_left_cancel₀ one_sub_X_ne_zero
      rw [← hd,hp,pow_succ]
      ring
    exact ih _ hnext

#print axioms divideOneMinusPow_of_factor

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
