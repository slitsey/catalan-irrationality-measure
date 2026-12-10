/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Linear isometries, orthogonal complements, and product decompositions

A linear isometry `f : E →ₗᵢ[𝕜] F` out of a complete inner product space identifies `F` with the
product of `E` and the orthogonal complement of the range of `f`, by `(u, w) ↦ f u + w`. Read
through this identification, `f` itself is the inclusion `u ↦ (u, 0)` of the first factor. This is
the normal form in which Mathlib's `Manifold.IsImmersionAt` asks for a map to be written in charts,
so this decomposition is what exhibits a linear isometry, and the maps of spheres and balls it
induces, as immersions.

A linear isometry also carries the orthogonal complement of a vector into the orthogonal
complement of its image; this is how it transports the stereographic charts of unit spheres. For
Euclidean spaces, a linear isometry matching a pair of standard basis vectors matches the
corresponding coordinates; this is how it transports the half-space charts of closed balls.

An isometry between the orthogonal complements of two unit vectors extends uniquely to
an ambient isometry sending one vector to the other. This extension works over both real
and complex inner product spaces, without completeness or dimension assumptions.

Orthogonal line coordinates associated with a unit vector identify the ambient space with
the product of its orthogonal hyperplane and the scalar line. The `L²` product version is
isometric; the ordinary product version is a continuous linear equivalence used for line
sections and product integration.

Along a smooth family of linear isometries of a finite-dimensional inner product space, the
inverses again depend smoothly on the parameter: expanding in an orthonormal basis `bᵢ`,
`(R p)⁻¹ x = ∑ i, ⟪R p bᵢ, x⟫ bᵢ`. So a smooth path of linear isometries moves the unit sphere by
diffeomorphisms.

## Main definitions

* `TauCeti.orthogonalLineIsometry` and `TauCeti.orthogonalLineEquiv`: orthogonal line coordinates.
* `LinearIsometry.prodOrthogonalRangeEquiv`: the continuous linear equivalence
  `E × (range f)ᗮ ≃L[𝕜] F` given by `(u, w) ↦ f u + w`.
* `LinearIsometry.orthogonalComplementSingletonMap`: the restriction of a linear isometry to a map
  `(𝕜 ∙ v)ᗮ →ₗᵢ[𝕜] (𝕜 ∙ w)ᗮ`, where `w` is the image of `v`.

* `LinearIsometryEquiv.extendOrthogonalComplement`: extend an isometry of orthogonal
  complements by its prescribed action on the radial line.

## Main results

* `LinearIsometry.apply_eq_of_map_single`: a linear isometry of Euclidean spaces sending the `i`-th
  standard basis vector to the `j`-th one reads the `i`-th coordinate off as the `j`-th coordinate
  of the image.
* `LinearMap.eq_of_apply_eq_of_eqOn_orthogonal`: linear maps agreeing on a vector and
  its orthogonal complement are equal, without a unit-norm assumption.
* `LinearIsometryEquiv.eq_extendOrthogonalComplement_iff`: a linear isometry equals the
  extension if and only if it agrees with it on the unit vector and its orthogonal complement.
* `LinearIsometryEquiv.inner_toLinearEquiv_conj_apply`: the matrix entries of an operator
  conjugated by a linear isometry equivalence.
* `LinearIsometryEquiv.forall_orthonormal_iff`: a condition holds along all orthonormal families
  in the target of a linear isometry equivalence exactly when it holds for the images of all
  orthonormal families in its source.
* `LinearIsometryEquiv.forall_orthonormal_sum_inner_conj_iff`,
  `LinearIsometryEquiv.forall_orthonormal_sum_re_inner_conj_iff`: a condition on the diagonal sums
  `∑ᵢ ⟪T wᵢ, wᵢ⟫` (resp. on their real parts `∑ᵢ re ⟪T wᵢ, wᵢ⟫`) of an operator along all
  orthonormal families is invariant under conjugation by a linear isometry equivalence.
* `ContDiff.linearIsometryEquiv_symm_apply`: the inverses along a smooth family of linear
  isometries of a finite-dimensional space form a smooth family.
-/

public section

noncomputable section

namespace LinearIsometry

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

section ProdOrthogonalRange

variable [CompleteSpace E]

end ProdOrthogonalRange

section EuclideanSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

end EuclideanSpace

end LinearIsometry

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] {x : E}

end LinearMap

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {x : E} {y : F}

end LinearIsometryEquiv

namespace LinearIsometryEquiv

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

end LinearIsometryEquiv

namespace Submodule

open Module
open scoped InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {e : F}

end Submodule

namespace TauCeti

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isometric form of orthogonal line coordinates, using the `L²` norm on the product.
Constructed from Mathlib's `Submodule.orthogonalDecomposition` and
`LinearIsometryEquiv.toSpanUnitSingleton`. -/
def orthogonalLineIsometry (e : E) (he : ‖e‖ = 1) :
    WithLp 2 ((ℝ ∙ e)ᗮ × ℝ) ≃ₗᵢ[ℝ] E :=
  (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ _) (.toSpanUnitSingleton e he)).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
      (ℝ ∙ e).orthogonalDecomposition.symm)

@[simp]
theorem orthogonalLineIsometry_apply (e : E) (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    orthogonalLineIsometry e he (WithLp.toLp 2 (y, t)) = (y : E) + t • e := by
  simp [orthogonalLineIsometry, add_comm]

/-- Pythagoras in orthogonal line coordinates. -/
theorem norm_add_smul_sq (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    ‖(y : E) + t • e‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [← orthogonalLineIsometry_apply e he y t,
    (orthogonalLineIsometry e he).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

end TauCeti

/-! ### Smooth paths of linear isometries -/

