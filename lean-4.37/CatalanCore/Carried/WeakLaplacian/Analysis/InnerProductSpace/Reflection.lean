/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5,
  OpenAI GPT-6, Giada Franz
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Reflections in inner product spaces

For a submodule `K` admitting an orthogonal projection, `Submodule.coe_reflection` expresses the
reflection across `K`, as a bounded operator, as `2 P_K - 1`, and a linear isometry mapping `K`
onto itself commutes with that reflection (`Submodule.reflection_apply_of_map_eq`).
Equal-norm vectors with the same inner product against a fixed vector are related by a linear
isometry fixing that vector (`TauCeti.exists_linearIsometryEquiv_apply_eq_self_and_apply_eq`).
This fixed-vector isometry theorem is adapted from Giada Franz's local formalization and builds on
Mathlib's `Submodule.reflection_sub`. Two vectors of
the same norm with a real inner product are exchanged by the reflection in the hyperplane
orthogonal to their difference (`Submodule.reflection_sub_of_inner_comm`). In Euclidean
space, the reflection in the axis spanned by a basis vector `eᵢ` keeps the `i`-th coordinate and
negates the others (`EuclideanSpace.reflection_singleton_single_apply`).

Over `ℝ`, reflecting `x` across `K` changes its squared distance to `y` by `4 ⟪P x, y⟫`, where `P`
is the orthogonal projection onto `Kᗮ` (`Submodule.norm_reflection_sub_sq`). In finite dimension,
a linear map preserving the inner product whose fixed vectors form a hyperplane is the reflection in
that hyperplane (`LinearMap.reflection_fixedSubmodule_apply`).

The remaining lemmas describe reflection across the hyperplane perpendicular to a vector in a real
inner product space. They supply the reflection identities used by the half-space Green kernel,
and the splitting of the squared distance from a point of the hyperplane into the squared distance
to the foot of a point and its squared height (`TauCeti.norm_sub_sq_eq_of_inner_eq_zero`). For a
linear isometry `ι : ℂ → F`, the reflection in the hyperplane perpendicular to `ι i` is complex
conjugation on the plane `ι ℂ` (`LinearIsometry.reflection_orthogonal_singleton_map_I`).

In dimension at least two, every vector `v` is sent to `-v` by a linear isometry of determinant
`1` (`TauCeti.exists_det_eq_one_apply_eq_neg`). For nonzero `v`, this is the composition of the
reflections in the hyperplanes orthogonal to `v` and to a nonzero vector orthogonal to `v`.
In every nonzero finite dimension, the reflection in the hyperplane orthogonal to a nonzero vector
is a linear isometry of determinant `-1` (`TauCeti.exists_det_eq_neg_one`), so of negative
determinant as a continuous linear map (`TauCeti.exists_det_neg`).

`LinearIsometry.exists_contDiff_path_reflection_orthogonal_range` gives a smooth path from the
identity to a half-turn in any distinguished complex plane, by composing two hyperplane
reflections. It supplies the sphere motion which interchanges the two halves of a connected sum.

In the same way, two unit vectors `a` and `b` with `a ≠ -b` are joined by a rotation in the plane
they span: reflecting in the hyperplane orthogonal to `a` and then in the one orthogonal to `a + b`
(`TauCeti.pairRotation`) sends `a` to `b` and fixes every vector orthogonal to both. Away from
`b = -a` this rotation depends continuously on `b` (`ContinuousOn.pairRotation_apply`), so it
moves a fixed point of a sphere continuously to every point of the complement of its antipode, as
local trivializations of bundles of frames over the sphere need. Moving the second normal from `a`
to `a + b` connects this rotation to the identity by an analytic path of linear isometries
(`TauCeti.exists_contDiff_path_apply_eq`).

Composing four such reflections rotates a whole `C^k` path `u` of unit vectors orthogonal to a
vector `v` back to its value `u s₀`, by a `C^k` family of linear isometries fixing `v`, as soon as
the orthogonal complement of `v` has dimension at least three
(`TauCeti.exists_contDiff_linearIsometryEquiv_apply_eq`). The rotations pass through an auxiliary
unit vector `p` orthogonal to `v` with `u s + p ≠ 0` for every `s`
(`TauCeti.exists_forall_add_ne_zero`), which exists because the cone `(s, r) ↦ -r • u s` is the
image of a plane and so misses a point of the orthogonal complement.

More generally, every linear isometry of determinant `1` of a finite-dimensional real inner product
space is the time-one map of an analytic path of linear isometries starting at the identity
(`LinearIsometryEquiv.exists_contDiff_path_of_det_eq_one`). By the Cartan–Dieudonné theorem
(`LinearIsometryEquiv.reflections_generate_dim`) such an isometry is a product of hyperplane
reflections, an even number of them nontrivial, since each hyperplane reflection has determinant
`-1` (`TauCeti.linearEquiv_det_reflection_orthogonal_singleton`). The product of the reflections in
the hyperplanes orthogonal to unit vectors `a` and `b` is joined to the identity by moving the
normal of the reflection applied second from `a` to `b` along the segment between them, which
avoids `0` unless `b = -a`; the remaining reflections are absorbed by conjugation.
-/

public section

noncomputable section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

end Submodule

namespace Submodule

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

end Submodule

namespace LinearMap

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

end LinearMap

namespace EuclideanSpace

end EuclideanSpace

namespace TauCeti

open InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

end TauCeti

end

noncomputable section

namespace LinearIsometry

open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ι : ℂ →ₗᵢ[ℝ] E)

end LinearIsometry

namespace TauCeti

open scoped RealInnerProductSpace ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

end TauCeti

namespace LinearIsometryEquiv

open scoped RealInnerProductSpace ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `e` is the time-one map of an analytic path of linear isometries starting at the identity. -/
private def IsJoinedToOne (e : F ≃ₗᵢ[ℝ] F) : Prop :=
  ∃ R : ℝ → F ≃ₗᵢ[ℝ] F, ContDiff ℝ ω (fun p : ℝ × F => R p.1 p.2) ∧ (∀ x, R 0 x = x) ∧
    ∀ x, R 1 x = e x

/-- Paths from the identity multiply pointwise. -/
private theorem IsJoinedToOne.mul {e f : F ≃ₗᵢ[ℝ] F} (he : IsJoinedToOne e)
    (hf : IsJoinedToOne f) : IsJoinedToOne (e * f) := by
  obtain ⟨R, hR, hR₀, hR₁⟩ := he
  obtain ⟨S, hS, hS₀, hS₁⟩ := hf
  refine ⟨fun t => R t * S t, ?_, fun x => ?_, fun x => ?_⟩
  · simp only [coe_mul, Function.comp_apply]
    exact hR.comp (contDiff_fst.prodMk hS)
  · simp [hR₀, hS₀]
  · simp [hR₁, hS₁]

end LinearIsometryEquiv

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

end Submodule
