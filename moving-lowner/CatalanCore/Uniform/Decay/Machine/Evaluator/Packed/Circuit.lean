module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Mass

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

open Polynomial

/-- Integer arithmetic circuits. Polynomial multiplication is evaluated by one
Gaussian integer multiplication, never by a coefficient-list convolution. -/
inductive Circuit where
  | constant : GaussianInt → Circuit
  | indeterminate : Circuit
  | add : Circuit → Circuit → Circuit
  | multiply : Circuit → Circuit → Circuit
  | power : Circuit → ℕ → Circuit

/-- Evaluation in any target ring; in the hot path the target is GaussianInt. -/
def Circuit.evaluate {R : Type*} [CommRing R] (f : GaussianInt →+* R) (x : R) : Circuit → R
  | .constant c => f c
  | .indeterminate => x
  | .add a b => a.evaluate f x + b.evaluate f x
  | .multiply a b => a.evaluate f x * b.evaluate f x
  | .power a k => (a.evaluate f x)^k

noncomputable def Circuit.polynomial (e : Circuit) : Polynomial GaussianInt :=
  e.evaluate Polynomial.C X

/-- The integer numerator coefficient-mass bound, including every scale factor. -/
def Circuit.cap : Circuit → ℕ
  | .constant c => gaussianMass c
  | .indeterminate => 1
  | .add a b => a.cap + b.cap
  | .multiply a b => a.cap * b.cap
  | .power a k => a.cap^k

def Circuit.degreeBound : Circuit → ℕ
  | .constant _ => 0
  | .indeterminate => 1
  | .add a b => max a.degreeBound b.degreeBound
  | .multiply a b => a.degreeBound + b.degreeBound
  | .power a k => a.degreeBound*k

 theorem Circuit.eval_exact (e : Circuit) (x : GaussianInt) :
    e.evaluate (RingHom.id _) x = e.polynomial.eval x := by
  induction e with
  | constant c => simp [Circuit.evaluate, Circuit.polynomial]
  | indeterminate => simp [Circuit.evaluate, Circuit.polynomial]
  | add a b ha hb => simp_all [Circuit.evaluate, Circuit.polynomial, Polynomial.eval₂_pow]
  | multiply a b ha hb => simp_all [Circuit.evaluate, Circuit.polynomial, Polynomial.eval₂_pow]
  | power a k ha => simp_all [Circuit.evaluate, Circuit.polynomial, Polynomial.eval₂_pow]

 theorem Circuit.complex_exact (e : Circuit) (x : ℂ) :
    e.evaluate GaussianInt.toComplex x = e.polynomial.eval₂ GaussianInt.toComplex x := by
  induction e with
  | constant c => simp [Circuit.evaluate, Circuit.polynomial]
  | indeterminate => simp [Circuit.evaluate, Circuit.polynomial]
  | add a b ha hb => simp_all [Circuit.evaluate, Circuit.polynomial, Polynomial.eval₂_pow]
  | multiply a b ha hb => simp_all [Circuit.evaluate, Circuit.polynomial, Polynomial.eval₂_pow]
  | power a k ha => simp_all [Circuit.evaluate, Circuit.polynomial, Polynomial.eval₂_pow]

 theorem Circuit.mass_le (e : Circuit) : polynomialMass e.polynomial ≤ e.cap := by
  have hconst (c : GaussianInt) : polynomialMass (C c) = gaussianMass c := by
    rw [← Polynomial.monomial_zero_left, polynomialMass_monomial]
  have hpow (p : Polynomial GaussianInt) (k : ℕ) :
      polynomialMass (p^k) ≤ (polynomialMass p)^k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, hconst]; decide
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (polynomialMass_mul _ _).trans (Nat.mul_le_mul_right _ ih)
  induction e with
  | constant c => exact (hconst c).le
  | indeterminate =>
    have hx : polynomialMass (X : Polynomial GaussianInt) = 1 := by
      rw [← Polynomial.monomial_one_one_eq_X, polynomialMass_monomial]
      rfl
    exact hx.le
  | add a b ha hb =>
    exact (polynomialMass_add _ _).trans (Nat.add_le_add ha hb)
  | multiply a b ha hb =>
    exact (polynomialMass_mul _ _).trans (Nat.mul_le_mul ha hb)
  | power a k ha =>
    exact (hpow _ _).trans (Nat.pow_le_pow_left ha k)

 theorem Circuit.degree_le (e : Circuit) : e.polynomial.natDegree ≤ e.degreeBound := by
  induction e with
  | constant c => simp [Circuit.polynomial, Circuit.evaluate, Circuit.degreeBound]
  | indeterminate => exact Polynomial.natDegree_X_le
  | add a b ha hb =>
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max ha hb)
  | multiply a b ha hb =>
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
  | power a k ha =>
    have hpow : (a.polynomial^k).natDegree ≤ k*a.polynomial.natDegree := Polynomial.natDegree_pow_le
    exact hpow.trans (by dsimp [Circuit.degreeBound]; nlinarith)

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


