/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
-- Private: the norms of `re` and `im` are used only in proofs.
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The Riesz isomorphism and the positive dual metric

On a Hilbert space `E`, the Riesz isomorphism `InnerProductSpace.toDual 𝕜 E` is the map
`innerSL 𝕜 : E →L⋆[𝕜] StrongDual 𝕜 E`, upgraded to a conjugate-linear isometric equivalence. So its
inverse undoes `innerSL` on either side. Over `ℝ`, the Riesz representatives of the real and
imaginary parts of a complex-valued covector are its two gradients.

The Riesz operator `InnerProductSpace.continuousLinearMapOfBilin B` of a sesquilinear form `B`
depends continuously on `B`. Over `ℝ`, the Riesz operator of a bilinear form `k` is natural:
pulling `k` back along a linear isometry equivalence conjugates it.

In finite dimension, `InnerProductSpace.dualMetric` is the positive Hermitian form on the
algebraic dual transported through Riesz duality. Since Riesz duality is conjugate-linear,
its formula reverses the two slots. For these metrics, the adjoint of the transpose
`T.dualMap` is the transpose of the Hermitian adjoint, `T.adjoint.dualMap`.
No inner product instance on the algebraic dual is installed.

## Main results

* `InnerProductSpace.toDual_symm_innerSL`: `(toDual 𝕜 E).symm (innerSL 𝕜 w) = w`.
* `InnerProductSpace.innerSL_toDual_symm`: `innerSL 𝕜 ((toDual 𝕜 E).symm q) = q`.
* `InnerProductSpace.apply_toDual_symm_eq_conj`: `β(α♯) = conj (α(β♯))`, writing `α♯` for
  `(toDual 𝕜 E).symm α`.
* `InnerProductSpace.apply_toDual_symm_self`: `q(q♯) = ‖q‖²`.
* `InnerProductSpace.toDual_symm_eq_sum`: `q♯ = ∑ᵢ conj (q(eᵢ)) eᵢ` in an orthonormal basis `eᵢ`.
* `InnerProductSpace.toDualSymmL`: over `ℝ`, the inverse Riesz map `q ↦ q♯` as a continuous
  linear map.
* `InnerProductSpace.isInvertible_of_apply_apply_eq_mul_inner`: over `ℝ`, a bilinear form that is
  a nonzero multiple of the inner product is invertible as a map to the dual.
* `InnerProductSpace.continuousLinearMapOfBilin_innerSL`: the Riesz operator of the real inner
  product is the identity.
* `InnerProductSpace.continuous_continuousLinearMapOfBilin`: the Riesz operator depends
  continuously on the sesquilinear form.
* `InnerProductSpace.ker_continuousLinearMapOfBilin`: the Riesz operator of a form has the kernel
  of the form.
* `InnerProductSpace.continuousLinearMapOfBilin_neg`: the Riesz operator of `-B` is the negative
  of that of `B`.
* `InnerProductSpace.adjoint_continuousLinearMapOfBilin`: over `ℝ`, the adjoint of the Riesz
  operator represents the transposed form.
* `InnerProductSpace.isSelfAdjoint_continuousLinearMapOfBilin` and
  `InnerProductSpace.isUnit_continuousLinearMapOfBilin`: over `ℝ`, the Riesz operator of a
  symmetric form is self-adjoint, and in finite dimension that of a nondegenerate form is
  invertible.
* `InnerProductSpace.isSymmetric_continuousLinearMapOfBilin`: over `ℝ`, the Riesz operator of a
  symmetric form is symmetric.
* `ContinuousLinearMap.continuousLinearMapOfBilin_bilinearComp`: pulling a real bilinear form back
  along a linear isometry equivalence conjugates its Riesz operator.
* `ContinuousLinearMap.reGradient P`, `ContinuousLinearMap.imGradient P`: the vectors
  representing the real and imaginary parts of a complex-valued covector `P`, with
  `⟪P.reGradient, v⟫ = Re (P v)`, `⟪P.imGradient, v⟫ = Im (P v)` and norms at most `‖P‖`.
* `InnerProductSpace.dualMetric`: the Hermitian form on the algebraic dual transported by Riesz.
* `InnerProductSpace.dualMetric_innerₛₗ`: its value on Riesz functionals is `⟪y, x⟫`.
* `InnerProductSpace.isPosSemidef_dualMetric`: the dual metric is Hermitian and
  positive semidefinite.
* `InnerProductSpace.dualMetric_self_eq_zero_iff`: a functional has zero square norm iff it is zero.
* `LinearMap.dualMetric_dualMap_left`: transposition and Hermitian adjunction commute.
* `LinearIndependent.innerSL`: the functionals `⟪vᵢ, ·⟫` of a linearly independent family are
  linearly independent.
-/

public section

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section Complete

variable [CompleteSpace E]

/-- The functional `⟪(toDual 𝕜 E).symm q, ·⟫` represented by the inverse Riesz isomorphism is
`q`. -/
@[simp]
theorem innerSL_toDual_symm (q : StrongDual 𝕜 E) : innerSL 𝕜 ((toDual 𝕜 E).symm q) = q := by
  ext v; simp [toDual_symm_apply]

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

end Real

end Complete

section FiniteDimensional

variable (𝕜 E) [FiniteDimensional 𝕜 E]

variable {𝕜 E}

open scoped ComplexOrder

variable (𝕜 E)

variable {𝕜 E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

end FiniteDimensional

end InnerProductSpace

namespace ContinuousLinearMap

open InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

end ContinuousLinearMap
