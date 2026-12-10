module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Basic
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDerivatives

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

theorem polynomial_divX_expansion (p : ℂ[X]) (t : ℂ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t + t ^ 2 * p.divX.divX.eval t := by
  have h0 := congrArg (fun q : ℂ[X] => q.eval t) (Polynomial.X_mul_divX_add p)
  have h1 := congrArg (fun q : ℂ[X] => q.eval t) (Polynomial.X_mul_divX_add p.divX)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_divX, Nat.zero_add] at h0 h1
  linear_combination -h0 - t * h1

theorem polynomial_taylor_double (p : ℂ[X]) (a : ℂ) (h0 : p.eval a = 0)
    (h1 : p.derivative.eval a = 0) (t : ℂ) :
    p.eval (a + t) = t ^ 2 * (Polynomial.taylor a p).divX.divX.eval t := by
  have hp := polynomial_divX_expansion (Polynomial.taylor a p) t
  have he : (Polynomial.taylor a p).eval t = p.eval (a + t) := by
    simp only [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, add_comm t a]
  rw [he, Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, h0, h1] at hp
  simpa only [zero_mul, zero_add] using hp

theorem polynomial_taylor_simple (p : ℂ[X]) (a : ℂ) (h0 : p.eval a = 0) (t : ℂ) :
    p.eval (a + t) = t * (Polynomial.taylor a p).divX.eval t := by
  have hp := congrArg (fun q : ℂ[X] => q.eval t) (Polynomial.X_mul_divX_add (Polynomial.taylor a p))
  have he : (Polynomial.taylor a p).eval t = p.eval (a + t) := by
    simp only [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, add_comm t a]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.taylor_coeff_zero, h0, add_zero] at hp
  rw [he] at hp
  exact hp.symm

theorem polynomial_taylor_second (p : ℂ[X]) (a : ℂ) :
    2 * (Polynomial.taylor a p).divX.divX.eval 0 = p.derivative.derivative.eval a := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_divX]
  norm_num only [Nat.reduceAdd]
  rw [Polynomial.taylor_coeff]
  have hp := congrArg (fun q : ℂ[X] => q.eval a)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) 2) p)
  simpa using hp

#print axioms polynomial_taylor_double
#print axioms polynomial_taylor_second

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
