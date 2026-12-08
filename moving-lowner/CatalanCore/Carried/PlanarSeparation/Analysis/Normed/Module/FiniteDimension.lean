/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.Module
public import Mathlib.Topology.Algebra.Star
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Normed.Module.Span

/-!
# Finite-dimensional normed spaces

Over a complete nontrivially normed field every linear functional on a finite-dimensional normed
space is continuous, so the continuous dual `E →L[𝕜] 𝕜` coincides with the algebraic dual
`Module.Dual 𝕜 E`. Mathlib records that coincidence as the linear equivalence
`LinearMap.toContinuousLinearMap`; this file reads off consequences of it that dimension counts
need: every continuous functional on a space injecting into it extends to it, hence the annihilator
of a subspace in the continuous dual has the complementary dimension, and the subspace is its
common kernel. That the continuous dual has the same dimension as the space,
`ContinuousLinearMap.dual_finrank_eq`, holds for any finite-dimensional Hausdorff topological vector
space and is in `TauCeti.Topology.Algebra.Module.FiniteDimension`.

Two complements of the same space in a finite-dimensional space are continuously linearly
isomorphic. This allows pointwise choices of complements to be identified with a single model.
In real dimension one, equal-norm vectors agree up to sign; in particular, a nonzero-radius
sphere consists of two antipodal points. A one-dimensional normed space over `ℝ` or `ℂ` is
linearly isometric to its scalars.

A linear endomorphism of a finite-dimensional normed space that is bounded below by `c > 0` is
injective, hence invertible, and its inverse is bounded by `c⁻¹`.

Rescaled coordinates send any compact subset of a finite-dimensional real normed space into an
arbitrarily small ball of `Fin n → ℝ`.

A family of bases whose vectors depend continuously on a parameter has frame and coordinate maps
that depend continuously on the parameter in the operator norm. Conversely, near a point where a
continuous family of vectors in subspaces of constant dimension is linearly independent, the
vectors span those subspaces.

## Main results

* `ContinuousLinearMap.surjective_compL_flip_of_injective`: precomposition with an injective map
  into a finite-dimensional space is surjective on continuous duals.
* `StrongDual.finrank_add_finrank_polarSubmodule`: a subspace and its annihilator in the continuous
  dual have complementary dimensions.
* `StrongDual.mem_iff_forall_mem_polarSubmodule`: a subspace is the common kernel of its
  annihilator in the continuous dual.
* `TauCeti.finiteDimensional_of_finite_sphere`: a real normed space with a finite unit sphere is
  finite-dimensional.
* `TauCeti.nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv`: complements of
  the same space in a finite-dimensional space are isomorphic.
* `TauCeti.exists_isOpen_linearIndependent_span_range_eq`: a continuous family of vectors in
  subspaces of constant dimension, linearly independent at a point, spans the subspaces nearby.
* `TauCeti.continuous_det_div_conj`: the determinant phase `det A / conj (det A)` of a continuous
  family of continuous linear automorphisms varies continuously.
* `Module.Basis.continuous_equivFunL_symm_of_continuous`,
  `Module.Basis.continuous_equivFunL_of_continuous`: a family of bases whose vectors depend
  continuously on a parameter has continuously varying frame and coordinate maps.
* `Module.Basis.isBounded_of_norm_apply_le`: a set of continuous linear maps whose values on a
  finite basis are uniformly bounded is bounded.
* `ContinuousLinearEquiv.piRing_apply`, `ContinuousLinearEquiv.piRing_symm_apply`: the
  identification of maps out of a coordinate space with their values on the standard basis.
* `IsCompact.exists_continuousLinearEquiv_mapsTo_ball`: linear coordinates sending a compact set
  into a given ball around the origin.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- In a one-dimensional real normed space, vectors of equal norm agree up to sign. -/
theorem eq_or_eq_neg_of_norm_eq_of_finrank_eq_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Module.finrank ℝ V = 1) {x y : V} (hn : ‖x‖ = ‖y‖) :
    x = y ∨ x = -y := by
  by_cases hy : y = 0
  · left
    simpa [hy] using hn
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h hy x
  have hc : |c| = 1 := by
    simpa [norm_smul, Real.norm_eq_abs, norm_ne_zero_iff.mpr hy] using hn
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp hc with hc | hc <;>
    simp [hc]

/-- A real normed space whose unit sphere is finite is finite-dimensional: the sphere spans the
space, since every nonzero vector is a multiple of a unit vector. -/
theorem finiteDimensional_of_finite_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Finite (Metric.sphere (0 : V) 1)) : FiniteDimensional ℝ V := by
  have hspan : Submodule.span ℝ (Metric.sphere (0 : V) 1) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [norm_smul, hx]))
  exact Module.finite_def.2 (hspan ▸ Submodule.fg_span (Set.toFinite _))

section Star

open scoped ComplexConjugate

variable {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [StarRing 𝕜]
  [ContinuousStar 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace X]

end Star

end TauCeti

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {Y : Type*} [TopologicalSpace Y] {ι : Type*} [Finite ι] {B : Y → Basis ι 𝕜 F}

end Module.Basis

namespace ContinuousLinearEquiv

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

end ContinuousLinearEquiv

namespace LinearMap

variable {K V : Type*} [DivisionRing K] [NormedAddCommGroup V] [Module K V] [FiniteDimensional K V]

end LinearMap

end
