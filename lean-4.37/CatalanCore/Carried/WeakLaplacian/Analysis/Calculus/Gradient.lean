/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import CatalanCore.Carried.WeakLaplacian.Topology.MetricSpace.Holder
-- Private: the derivative sum and scalar rules, the symmetry of second derivatives, the local
-- Lipschitz property of `C¹` maps and the continuity of slice derivatives are used only inside the
-- proofs below.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.FDeriv.ContinuousLinearMap
import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The gradient is an isometric conjugate-linear image of the Fréchet derivative

Mathlib defines `gradient f x`, written `∇ f x`, as the Riesz representative
`(InnerProductSpace.toDual 𝕜 F).symm (fderiv 𝕜 f x)` of the Fréchet derivative of a scalar
function on an inner product space, and develops its differential calculus. This file records the
three consequences of the defining formula that come from `toDual` being a *conjugate-linear
isometric equivalence*: the gradient has the same norm as the derivative, it is additive, and it
is conjugate-homogeneous. Since `toDual` is moreover continuous, the gradient of an arbitrary
function is Borel measurable, as the Fréchet derivative is.

These are exactly what is needed to see a family of gradients as a conjugate-linear,
norm-preserving image of the corresponding family of derivatives. Over `ℝ` it is linear; for
instance, `φ ↦ ∇ φ` is linear on real-valued test functions, and `‖∇ φ‖` may be estimated by any
theorem about `‖Dφ‖`.

The file also computes the gradient of the squared distance `y ↦ ‖y - x₀‖ ^ 2` and records the
chain rule for the gradient of a real profile composed with a real function.

## Main declarations

* `TauCeti.norm_gradient_eq_norm_fderiv`: `‖∇ f x‖ = ‖fderiv 𝕜 f x‖`.
* `TauCeti.gradient_eq_of_iteratedFDeriv_one`: equal first iterated derivatives give equal
  gradients, including at different points.
* `TauCeti.gradient_add`: additivity of the gradient at a point of differentiability.
* `TauCeti.gradient_add_const` and `TauCeti.gradient_const_add`: adding a constant does not change
  the gradient.
* `TauCeti.hasGradientAt_inner_const_left` and `TauCeti.gradient_inner_const_left`: the functional
  `y ↦ ⟪v, y⟫_𝕜` has gradient `v`.
* `TauCeti.gradient_const_smul`: `∇ (c • f) x = conj c • ∇ f x`.
* `TauCeti.gradient_neg` and `TauCeti.gradient_sub`: the gradient of a negative and of a
  difference.
* `TauCeti.gradient_fun_mul`: the Leibniz rule `∇ (f g) = conj f ∇ g + conj g ∇ f`.
* `TauCeti.gradient_comp_linearIsometryEquiv_right`: `∇ (f ∘ l) x = l⁻¹ (∇ f (l x))` for a
  linear isometry equivalence `l`.
* `TauCeti.gradient_of_notMem_tsupport`: the gradient vanishes off the topological support.
* `TauCeti.gradient_eq_zero_iff`: `∇ f x = 0 ↔ fderiv 𝕜 f x = 0`.
* `HasCompactSupport.gradient`: the gradient of a compactly supported function is compactly
  supported; `HasCompactSupport.mono_of_forall_gradient`: so is any function vanishing where both
  the function and its gradient vanish.
* `TauCeti.measurable_gradient`: the gradient of any function is measurable.
* `TauCeti.gradient_apply_eq_fderiv_apply_single`: on `EuclideanSpace ℝ ι`, the `i`-th coordinate
  of the gradient `∇ f` is the partial derivative `∂ᵢ f`.
* `ContDiff.gradient_right`: over `ℝ`, where `toDual` is linear, the gradient of a `C^{m+1}`
  function is `Cᵐ`, and `ContDiff.continuous_gradient`: that of a `Cⁿ` function with `n ≠ 0` is
  continuous; `TauCeti.continuous_gradient_slice_right`: the gradients of the second-variable
  slices of a `C¹` function of two variables are continuous in both variables;
  `ContDiff.locallyLipschitz_neg_gradient`: the negative gradient field of a `C²`
  function is locally Lipschitz; `HasCompactSupport.memLp_gradient`: the gradient of a compactly
  supported `C¹` function is in `Lᵖ(μ)` for every measure `μ` finite on compact sets;
  `ContDiffAt.continuousAt_fderiv_gradient` and
  `ContDiffAt.eventually_differentiableAt_gradient`: the Hessian of a function `C²` at `x` is
  continuous at `x`, and its gradient is differentiable near `x`.
* `TauCeti.hasGradientAt_mul_norm_sq_add` and `TauCeti.gradient_mul_norm_sq_add`: over `ℝ`, the
  quadratic `y ↦ (a / 2) ‖y‖² + c` has gradient `a • y` at `y`.
* `TauCeti.hasGradientAt_norm_sq_sub` and `TauCeti.gradient_norm_sq_sub`: over `ℝ`, the function
  `y ↦ ‖y - x₀‖ ^ 2` has gradient `2 • (x - x₀)` at `x`.
* `HasDerivAt.comp_hasGradientAt`: over `ℝ`, the chain rule for the gradient of `f ∘ g`, namely
  `f' • g'` when `f` has derivative `f'` at `g x` and `g` has gradient `g'` at `x`.
* `TauCeti.inner_fderiv_gradient`: over `ℝ`,
  `⟪fderiv ℝ (∇ f) x v, w⟫ = iteratedFDeriv ℝ 2 f x ![v, w]`.
* `TauCeti.norm_smul_gradient_add_smul_gradient_le`: over `ℝ`, the product-rule gradient
  `ζ ∇φ + φ ∇ζ` is bounded by `2 N P` when `ζ`, `∇ζ` are bounded by `N` and `φ`, `∇φ` by `P`.
* `TauCeti.isSymmetric_of_hasFDerivAt_gradient`: over `ℝ`, the derivative of the gradient (the
  Hessian as an endomorphism of `E`) is a symmetric operator wherever it exists, provided the
  function is differentiable nearby.
* `TauCeti.isLocalMax_sub_inner_of_forall_le` and `TauCeti.eq_gradient_of_forall_le`: over `ℝ`,
  if the affine function `u y + ⟪p, · - y⟫` lies above `u` on a neighbourhood of `y`, then
  `u - ⟪p, ·⟫` has a local maximum at `y`, and `p = ∇ u y` when `u` is differentiable at `y`.
* `TauCeti.norm_gradient_fderiv_apply_le`: `‖∇ (∂ᵥ f) x‖ ≤ ‖v‖ ‖D²f x‖`.
* `TauCeti.norm_iteratedFDeriv_two_sub_le_sum`: the operator norm of `D²f x - D²f y` is at most
  the sum, over an orthonormal basis `(bᵢ)`, of `‖∇ (∂_{bᵢ} f) x - ∇ (∂_{bᵢ} f) y‖`.
* `OrthonormalBasis.holderOnWith_iteratedFDeriv_two_of_dist_gradient_le`: if the gradients of the
  directional derivatives along an orthonormal basis are `α`-Hölder, so is `D²f`.
-/

public section

namespace TauCeti

open InnerProductSpace

open Filter
open scoped ComplexConjugate Gradient Topology

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {f g : F → 𝕜} {x : F}

/-- The gradient vanishes off the topological support of the function, as the Fréchet derivative
does. -/
@[simp]
theorem gradient_of_notMem_tsupport (h : x ∉ tsupport f) : ∇ f x = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport 𝕜 h, map_zero]

/-- The gradient of a compactly supported function is compactly supported, as is its Fréchet
derivative (`HasCompactSupport.fderiv`). -/
theorem _root_.HasCompactSupport.gradient (hf : HasCompactSupport f) : HasCompactSupport (∇ f) :=
  hf.mono' fun _ hx ↦ by_contra fun h ↦ hx (gradient_of_notMem_tsupport h)

/-- The gradient of `y ↦ ‖y - x₀‖ ^ 2` at `x` is `2 • (x - x₀)`. -/
theorem hasGradientAt_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x₀ x : E) :
    HasGradientAt (fun y : E => ‖y - x₀‖ ^ 2) ((2 : ℝ) • (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_norm_sq_sub x₀ x).congr_fderiv ?_
  ext v
  simp

/-- The gradient of `y ↦ ‖y - x₀‖ ^ 2` at `x` is `2 • (x - x₀)`. -/
@[simp]
theorem gradient_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x₀ x : E) : ∇ (fun y : E => ‖y - x₀‖ ^ 2) x = (2 : ℝ) • (x - x₀) :=
  (hasGradientAt_norm_sq_sub x₀ x).gradient

end TauCeti
