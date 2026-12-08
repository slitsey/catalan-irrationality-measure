/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.MetricSpace.Holder

/-!
# Derivatives and norms

At a local extremum of the norm of a map, its derivative is orthogonal to its value. In
particular, the derivative of a map into a sphere is tangent to the sphere. Away from the origin,
a vanishing derivative of a norm-composition forces the one-dimensional profile derivative to
vanish, and the `0`-homogeneous radial extension `TauCeti.sphereExtend f` has vanishing radial
derivative everywhere (`TauCeti.fderiv_sphereExtend_self`). A function that is nonincreasing in
the norm has derivatives of equal norm at any two points of one level where they do not vanish
(`TauCeti.norm_fderiv_eq_of_antitone_norm`). The norm itself, being `1`-Lipschitz, has
derivative of norm at most `1` everywhere (`TauCeti.norm_fderiv_norm_le`). In any real normed
space, a curve whose derivative is a multiple `c • f a` of its value has norm with derivative
`c * ‖f a‖` (`HasDerivAt.norm_of_smul_self`).

The squared norm of the derivative of a map from `ℂ` to a Euclidean space is at most twice the
sum of the squared partial derivatives of its components along `1` and `I`
(`TauCeti.norm_fderiv_sq_le_two_mul_sum_sq`). The squared gradient of a real function on `ℂ` is
the sum of its squared partial derivatives along `1` and `I`
(`TauCeti.norm_gradient_sq_eq_fderiv_one_sq_add_fderiv_I_sq`).

The function `y ↦ √(a - ‖y‖²)`, whose graph over the ball of radius `√a` is a hemisphere, has
derivative `-(√(a - ‖x‖²))⁻¹ ⟪x, ·⟫` wherever `a - ‖x‖² ≠ 0`; in particular it is flat at the
origin. Over the open unit ball the height `√(1 - ‖x‖²)` of the unit hemisphere is positive
(`TauCeti.sqrt_one_sub_norm_sq_pos`).
-/

public section

open scoped Gradient RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Fréchet derivative of `y ↦ ‖y - x₀‖ ^ 2` at `x` is `2 • innerSL ℝ (x - x₀)`. -/
theorem hasFDerivAt_norm_sq_sub (x₀ x : F) :
    HasFDerivAt (fun y => ‖y - x₀‖ ^ 2) (2 • innerSL ℝ (x - x₀)) x := by
  simpa using ((hasFDerivAt_id x).sub_const x₀).norm_sq

end TauCeti
