/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Basic.Sign.Basic
public import CatalanCore.Carried.Sturm.Algebra.Polynomial.LinearFactor
public import CatalanCore.Carried.Sturm.Algebra.Polynomial.Thom.Basic
public import CatalanCore.Carried.Sturm.Data.Nat.Factorial.NatCast
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Sign

/-! # One-sided polynomial signs

The first nonzero formal derivative determines a polynomial's sign immediately
to the right of a point. To the left, the parity of its root multiplicity
supplies the additional sign. These algebraic signs allow endpoint root-count
formulas to include multiple roots without choosing nearby evaluation points.

Both signs are zero for the zero polynomial. Over any ordered field they agree
with evaluation on sufficiently small open intervals on the appropriate side.
No completeness or Archimedean assumption is needed. The two signs agree exactly when the root
multiplicity is even, so a nonzero polynomial changes sign at a point exactly when its root
multiplicity there is odd.

Over a domain, the one-sided signs of the derivative at `a` are those of the increment
`p - p(a)` on the right and their negatives on the left. In particular, at a root the
derivative has the sign of `p` immediately to the right of the root and the opposite sign
immediately to the left.

## Main definitions

* `Polynomial.derivSignRight p a`: the sign of the first nonzero derivative of `p` at `a`.
* `Polynomial.derivSignLeft p a`: the parity-corrected left-hand sign of `p` at `a`.

## Implementation notes

Mathlib defines the real right-hand sign `Polynomial.signRight x p` analytically, as the eventual
sign of evaluation along `𝓝[>] x`. The signs here are algebraic and need only a commutative ring
with a linear order, so they remain separate. Over `ℝ`, the two right-hand signs agree by
`Polynomial.derivSignRight_eq_signRight` in `TauCeti.Analysis.Polynomial.SignRight`.

## References

S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Chapters 2 and 10.
-/

public section

open Polynomial SignType Set Topology

namespace Polynomial

section Definitions

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- The right-hand sign, computed from the derivative at the root multiplicity.
For a nonzero polynomial over an ordered field this is its first nonzero derivative.
The zero polynomial has sign zero. -/
noncomputable def derivSignRight (p : R[X]) (a : R) : SignType :=
  p.derivativeSign a (p.rootMultiplicity a)

/-- The left-hand sign is the right-hand sign corrected by multiplicity parity. -/
noncomputable def derivSignLeft (p : R[X]) (a : R) : SignType :=
  (-1) ^ p.rootMultiplicity a * p.derivSignRight a

/-- The derivative formula for the right-hand sign. -/
theorem derivSignRight_def (p : R[X]) (a : R) :
    p.derivSignRight a = sign ((derivative^[p.rootMultiplicity a] p).eval a) :=
  derivativeSign_def p a _

/-- The parity formula for the left-hand sign. -/
theorem derivSignLeft_def (p : R[X]) (a : R) :
    p.derivSignLeft a = (-1) ^ p.rootMultiplicity a * p.derivSignRight a := (rfl)

@[simp]
theorem derivSignRight_zero (a : R) : (0 : R[X]).derivSignRight a = 0 := by
  simp [derivSignRight_def]

@[simp]
theorem derivSignLeft_zero (a : R) : (0 : R[X]).derivSignLeft a = 0 := by
  simp [derivSignLeft_def]

section One

variable [ZeroLEOneClass R] [NeZero (1 : R)]

end One

/-- Away from a root, the right-hand sign is the sign of the value itself. -/
theorem derivSignRight_eq_sign_eval (p : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    p.derivSignRight a = sign (p.eval a) := by
  simp [derivSignRight_def, rootMultiplicity_eq_zero ha]

/-- Away from a root, the left-hand sign is also the sign of the value. -/
theorem derivSignLeft_eq_sign_eval (p : R[X]) {a : R} (ha : p.eval a ≠ 0) :
    p.derivSignLeft a = sign (p.eval a) := by
  simp [derivSignLeft_def, rootMultiplicity_eq_zero ha, derivSignRight_eq_sign_eval p ha]

end Definitions

section Transport

variable {R : Type*} [CommRing R] [LinearOrder R]

end Transport

section Neg

variable {R : Type*} [CommRing R] [LinearOrder R] [AddLeftMono R]

end Neg

section Derivative

variable {R : Type*} [CommRing R] [LinearOrder R] [NoZeroDivisors R]

omit [NoZeroDivisors R] in
/-- If the factorial of the root multiplicity of `q` at `a` vanishes in `R`, the right-hand sign
of `q` at `a` is zero: the derivative of that order evaluates at `a` to the factorial times the
value of the residual factor, hence to zero. -/
theorem derivSignRight_eq_zero_of_natCast_factorial_eq_zero {q : R[X]} {a : R}
    (h : ((q.rootMultiplicity a).factorial : R) = 0) : q.derivSignRight a = 0 := by
  rw [derivSignRight_def, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, h, zero_mul,
    sign_zero]

/-- At a root, the derivative has the right-hand sign of the polynomial. -/
theorem derivSignRight_derivative_of_isRoot {p : R[X]} {a : R} (ha : p.IsRoot a) :
    p.derivative.derivSignRight a = p.derivSignRight a := by
  by_cases hp : p = 0
  · simp [hp]
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  by_cases hmR : (p.rootMultiplicity a : R) = 0
  · -- The factorial of the multiplicity vanishes, and the derivative has at least this multiplicity
    -- unless it is zero, so both signs are zero.
    have hzero (q : R[X]) (hq : p.rootMultiplicity a ≤ q.rootMultiplicity a) :
        q.derivSignRight a = 0 :=
      derivSignRight_eq_zero_of_natCast_factorial_eq_zero
        (Nat.cast_factorial_eq_zero_of_le hm hmR hq)
    rw [hzero p le_rfl]
    by_cases hd : p.derivative = 0
    · rw [hd, derivSignRight_zero]
    refine hzero _ ((le_rootMultiplicity_iff hd).2 ?_)
    obtain ⟨g, hg⟩ := p.pow_rootMultiplicity_dvd a
    generalize p.rootMultiplicity a = m at hmR hg ⊢
    rw [hg, derivative_mul, derivative_X_sub_C_pow, hmR, map_zero]
    simp
  rw [derivSignRight, derivSignRight, derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors ha
      (mem_nonZeroDivisors_of_ne_zero hmR), derivativeSign_derivative, Nat.sub_add_cancel hm]

/-- At a root, the derivative has the opposite of the left-hand sign of the polynomial. -/
theorem derivSignLeft_derivative_of_isRoot {p : R[X]} {a : R} (ha : p.IsRoot a) :
    p.derivative.derivSignLeft a = -p.derivSignLeft a := by
  by_cases hp : p = 0
  · simp [hp]
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [derivSignLeft_def, derivSignLeft_def, derivSignRight_derivative_of_isRoot ha]
  by_cases hmR : (p.rootMultiplicity a : R) = 0
  · have : p.derivSignRight a = 0 :=
      derivSignRight_eq_zero_of_natCast_factorial_eq_zero
        (Nat.cast_factorial_eq_zero_of_le hm hmR le_rfl)
    simp [this]
  rw [derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors ha
    (mem_nonZeroDivisors_of_ne_zero hmR), hk]
  simp [pow_succ]

end Derivative

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Removing the full root factor gives the same sign as the first nonzero derivative. -/
theorem derivSignRight_eq_sign_eval_divByMonic (p : R[X]) (a : R) :
    p.derivSignRight a = sign ((p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a) := by
  rw [derivSignRight_def, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, sign_mul,
    sign_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]

end OrderedRing

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The algebraic one-sided signs are realized on intervals immediately to the
left and right, including at multiple roots and for the zero polynomial. -/
theorem exists_derivSignLeft_derivSignRight (p : R[X]) (a : R) :
    ∃ l u, l < a ∧ a < u ∧
      (∀ x ∈ Ioo l a, sign (p.eval x) = p.derivSignLeft a) ∧
      (∀ x ∈ Ioo a u, sign (p.eval x) = p.derivSignRight a) := by
  by_cases hp : p = 0
  · subst p
    exact ⟨a - 1, a + 1, by simp, by simp, by simp, by simp⟩
  -- Use the order topology only to choose a root-free interval for the cofactor.
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  let q := p /ₘ (X - C a) ^ p.rootMultiplicity a
  have hq : q.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
  have hc : ContinuousAt (fun x : R => sign (q.eval x)) a :=
    (continuousAt_sign_of_ne_zero hq).comp (x := a) q.continuousAt
  have he : ∀ᶠ x in nhds a, sign (q.eval x) = sign (q.eval a) :=
    hc.eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  obtain ⟨l, u, ⟨hla, hau⟩, hlu⟩ := he.exists_Ioo_subset
  have hs : sign (q.eval a) = p.derivSignRight a :=
    (derivSignRight_eq_sign_eval_divByMonic p a).symm
  have hf (x : R) : sign (p.eval x) =
      sign (x - a) ^ p.rootMultiplicity a * sign (q.eval x) := by
    conv_lhs => rw [← p.pow_mul_divByMonic_rootMultiplicity_eq a]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sign_mul, sign_pow, q]
  refine ⟨l, u, hla, hau, ?_, ?_⟩
  · intro x hx
    rw [hf, sign_neg (sub_neg.mpr hx.2), hlu ⟨hx.1, hx.2.trans hau⟩, hs,
      derivSignLeft_def]
  · intro x hx
    rw [hf, sign_pos (sub_pos.mpr hx.1), one_pow, one_mul,
      hlu ⟨hla.trans hx.1, hx.2⟩, hs]

end OrderedField

end Polynomial

namespace List

open Polynomial

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

end List
