/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.FieldDivision
public import CatalanCore.Carried.Sturm.Data.Nat.Factorial.NatCast
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! # Thom sign conditions from polynomial Rolle

Sign conditions on all formal derivatives are order-convex. Consequently a
nonzero polynomial has no root between two distinct points at which all its
derivatives have the same signs, and the signs of the positive-order derivatives
distinguish roots of a nonzero polynomial, including multiple roots. No
squarefreeness assumption is needed.
The finite Thom encoding records derivatives 1 through `natDegree`. The encoding of an
iterated derivative is a restriction of the encoding of `p`, and strictly monotone ring
embeddings preserve encodings. Negating or scaling `p` negates or scales its derivative signs,
and an affine substitution `X ↦ a X + b` multiplies the sign of the `k`th derivative by
`sign a ^ k` and moves the point to `a x + b`. The last
differing derivative sign and the next common sign determine the order of two points.
The only extra premise on the ordered field is polynomial Rolle, supplied by
`TauCeti.RealClosure.polynomialRolle_of_isRealClosed` over every real closed ordered field.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Propositions 2.27 and 2.28 (Thom's lemma and root encodings).
-/

public section


open Polynomial SignType Set

namespace Polynomial

section Basic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The sign of the `k`th formal derivative at `x`, including order zero. -/
noncomputable def derivativeSign (p : R[X]) (x : R) (k : ℕ) : SignType :=
  sign ((derivative^[k] p).eval x)

/-- Derivative signs are signs of evaluations of iterated formal derivatives. -/
theorem derivativeSign_def (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p x k = sign ((derivative^[k] p).eval x) := (rfl)

/-- Taking one derivative advances the derivative-sign index by one. -/
@[simp, grind =]
theorem derivativeSign_derivative (p : R[X]) (x : R) (k : ℕ) :
    derivativeSign p.derivative x k = derivativeSign p x (k + 1) := by
  simp only [derivativeSign_def, Function.iterate_succ_apply]

section Map

variable {S : Type*} [Semiring S] [LinearOrder S]

end Map

end Basic

section Neg

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

end Neg

section Scale

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

end Scale

section Affine

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

end Affine

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

end Polynomial
