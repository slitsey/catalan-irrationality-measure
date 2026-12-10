/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.Deriv
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Regroup

set_option autoImplicit true

public section

namespace TauCeti

open Complex

open scoped nonZeroDivisors NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **The derivative of an ideal term.**  Differentiating `f I / N(I) ^ s` in `s` returns the same
term weighted by `-log N(I)`.

Differentiating a sum of ideal terms termwise needs this at each term.  The logarithm is the
complex one, of a positive real argument: `N(I) ≥ 1` for a nonzero ideal, so it agrees with
`Real.log N(I)` and is real and nonnegative. -/
theorem hasDerivAt_idealTerm (f : IdealArithmeticFunction K) (I : (Ideal (𝓞 K))⁰) (s : ℂ) :
    HasDerivAt (fun z ↦ idealTerm K f z I)
      (-(Complex.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) * idealTerm K f s I)) s := by
  have hn : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 :=
    (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  -- An ideal term is the `L`-series term of the constant coefficient `f I` at `N(I)`, so
  -- Mathlib's `LSeries.hasDerivAt_term` already does the calculus.
  have h := LSeries.hasDerivAt_term (fun _ ↦ f I) (Ideal.absNorm (I : Ideal (𝓞 K))) s
  simp only [LSeries.term_of_ne_zero hn, LSeries.logMul] at h
  simpa [idealTerm_def, mul_div_assoc] using h

/-! ### The logarithmic weighting -/

namespace IdealArithmeticFunction

variable {K}

/-- **The logarithmic weighting of an ideal arithmetic function**: the pointwise product of `f`
with `log N(I)`.

It is the ideal-indexed counterpart of Mathlib's `LSeries.logMul`, and it is the coefficient
system that appears, up to a sign, when the ideal-indexed Dirichlet series of `f` is
differentiated in `s`. -/
noncomputable def logMul (f : IdealArithmeticFunction K) : IdealArithmeticFunction K :=
  fun I ↦ log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) * f I



end IdealArithmeticFunction

open IdealArithmeticFunction







namespace IdealArithmeticFunction

/-! ### Differentiating the regrouped `L`-series -/






end IdealArithmeticFunction

end TauCeti
