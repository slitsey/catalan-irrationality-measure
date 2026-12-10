module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

theorem square_dvd_of_eval_derivative_zero {K : Type*} [Field K] (p : K[X]) (t : K)
    (h0 : p.eval t=0) (h1 : p.derivative.eval t=0) : (X-C t)^2 ∣ p := by
  obtain ⟨q,hq⟩ := (Polynomial.dvd_iff_isRoot).mpr h0
  have hq0 : q.eval t=0 := by
    simpa [hq,Polynomial.derivative_mul] using h1
  obtain ⟨r,hr⟩ := (Polynomial.dvd_iff_isRoot).mpr hq0
  refine ⟨r,?_⟩
  rw [hq,hr]
  ring

theorem eval_derivative_zero_of_product {K : Type*} [Field K] (f g : K[X]) (t : K)
    (hf : f.eval t≠0) (h0 : (f*g).eval t=0) (h1 : (f*g).derivative.eval t=0) :
    g.eval t=0 ∧ g.derivative.eval t=0 := by
  have hg : g.eval t=0 := (mul_eq_zero.mp (by simpa only [Polynomial.eval_mul] using h0)).resolve_left hf
  refine ⟨hg,?_⟩
  have hh : f.eval t*g.derivative.eval t=0 := by
    simpa only [Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,hg,mul_zero,zero_add] using h1
  exact (mul_eq_zero.mp hh).resolve_left hf

#print axioms square_dvd_of_eval_derivative_zero
#print axioms eval_derivative_zero_of_product

end CatalanCore.Uniform.Root.G239.Curve
