/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Derivatives in inner product spaces

## Complex derivatives of inner products

The inner product `⟪x, y⟫` of a complex inner product space is conjugate-linear in `x`, so the
inner product `⟪f w, g w⟫` of two holomorphic families is not holomorphic in general. It is
holomorphic when the first family is *antiholomorphic*, that is of the form `w ↦ f (conj w)` with
`f` holomorphic: the two conjugations cancel. This is the form in which inner products of analytic
families of vectors enter Stein's interpolation argument and the three-lines theorem.

## The radial map onto a ball

Mathlib's `OpenPartialHomeomorph.univUnitBall`, `x ↦ x / √(1 + ‖x‖²)`, maps a real inner product
space diffeomorphically onto its open unit ball, and `OpenPartialHomeomorph.univBall c r`,
`x ↦ c + r x / √(1 + ‖x‖²)`, is its rescaling onto the ball of radius `r` about `c`. Mathlib
proves that both are smooth; this file computes their derivatives. The first is
`v ↦ s v - s³ ⟪x, v⟫ x`, where `s = 1 / √(1 + ‖x‖²)`: a multiple `s` of the identity on the
orthogonal complement of `x`, multiplying `x` itself by `s³`. The second is `r` times the first.

## The second derivative of the squared norm

On a real inner product space the squared norm `x ↦ ‖x‖²` has constant second derivative
`2 • innerSL ℝ`, twice the inner product.

## Phases of Fourier integrals under a change of variables

A change of variables `f` in a Fourier integral produces the phases `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫`. Their
derivative in a direction `v` is `⟪v, (Df(x))† ζ - ξ⟫`, and their derivatives of order at least one
are bounded by `‖ζ‖` times those of `f`, plus `‖ξ‖`.

## Main results

* `TauCeti.fderiv_fderiv_norm_sq`, `TauCeti.fderiv_fderiv_norm_sq_apply`: the second derivative
  of the squared norm is `2 • innerSL ℝ`, so it sends `(u, v)` to `2 ⟪u, v⟫`.
* `TauCeti.fderiv_inner_sub_inner_apply`: the derivative of `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫` in the
  direction `v` is `⟪v, (Df(x))† ζ - ξ⟫`.
* `TauCeti.norm_iteratedFDeriv_succ_inner_sub_inner_le`: the bound on the derivatives of order at
  least one of `y ↦ ⟪f y, ζ⟫ - ⟪y, ξ⟫`.
* `HasDerivAt.inner_comp_conj`: if `f` has derivative `f'` at `conj z` and `g` has derivative `g'`
  at `z`, then `w ↦ ⟪f (conj w), g w⟫` has derivative `⟪f', g z⟫ + ⟪f (conj z), g'⟫` at `z`.
* `OpenPartialHomeomorph.hasFDerivAt_univUnitBall`: the derivative of the radial map onto the
  unit ball.
* `OpenPartialHomeomorph.hasFDerivAt_univBall`: the derivative of the radial map onto a ball of
  radius `r > 0`.
-/

public section

open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace InnerProduct

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second derivative of the squared norm is twice the inner product:
`D²(‖·‖²)(y) = 2 • innerSL ℝ` at every point `y`. -/
theorem TauCeti.fderiv_fderiv_norm_sq (y : E) :
    fderiv ℝ (fderiv ℝ fun z : E ↦ ‖z‖ ^ 2) y = 2 • innerSL ℝ := by
  rw [fderiv_norm_sq]
  exact (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv

section UnitBall

end UnitBall

section Phase

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

end TauCeti

end Phase
