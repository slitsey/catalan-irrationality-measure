module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Division

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem horner_drop_of_factor (n : ℕ) (p : List ℂ) (q : ℂ[X])
    (hp : hornerPolynomial p=X^n*q) : hornerPolynomial (p.drop n)=q := by
  induction n generalizing p with
  | zero => simpa using hp
  | succ n ih =>
    cases p with
    | nil =>
      have he : q=0 := by
        have hz : X^(n+1)*q=(0 : ℂ[X]) := hp.symm
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ X_ne_zero)
      simp [he,hornerPolynomial]
    | cons a p =>
      have ha : a=0 := by
        have hh := congrArg (fun q : ℂ[X] => q.eval 0) hp
        simpa [hornerPolynomial] using hh
      have hnext : hornerPolynomial p=X^n*q := by
        apply mul_left_cancel₀ (X_ne_zero : (X : ℂ[X]) ≠ 0)
        simpa only [hornerPolynomial,ha,map_zero,zero_add,pow_succ,mul_assoc,mul_left_comm X] using hp
      simpa only [List.drop_succ_cons] using ih p hnext

theorem drop_divide_take_of_factor (bases : Powers) (x : ℂ) (a b n : ℕ)
    (p : List ℂ) (q : ℂ[X]) (hp : hornerPolynomial p=X^a*(1-X)^b*q)
    (hq : q.natDegree<n) :
    hornerPolynomial ((divideOneMinusPow (scalarOperations bases x) b (p.drop a)).take n)=q := by
  have hdrop : hornerPolynomial (p.drop a)=(1-X)^b*q :=
    horner_drop_of_factor a p _ (by simpa only [mul_assoc] using hp)
  have hdiv := divideOneMinusPow_of_factor bases x b (p.drop a) q hdrop
  rw [hornerPolynomial_take_eq _ n ?_,hdiv]
  intro i hi
  rw [hdiv]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hq hi)

#print axioms drop_divide_take_of_factor

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
