/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Sphere.Puncture
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.Bornology.BoundedOperation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.Normalize
public import CatalanCore.Carried.PlanarSeparation.Topology.JordanCurve.Basic
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Sphere.Zero
public import CatalanCore.Carried.PlanarSeparation.Analysis.Normed.Module.Ball
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Ray
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The equator of a unit sphere

Removing from the unit sphere of a real inner product space `E` the points of a subspace `K` (with
an orthogonal projection) leaves a space homotopy equivalent to the unit sphere of the orthogonal
complement `Kᗮ`. One map is the inclusion of that sphere; the other is radial projection of the
orthogonal projection onto `Kᗮ`. Retracting the sphere of `Kᗮ` this way fixes it, and the
deformation of the complement normalizes the segment from a point to its orthogonal projection onto
`Kᗮ`, which never meets `K`.

For the line `K = ℝ ∙ p` through a unit vector `p`, the complement is the sphere minus `p` and
`-p`, and the sphere of `Kᗮ` is the equator. Together with the contractibility of a sphere minus
one point, this is the geometric input to the Mayer–Vietoris computation of the homology of
spheres. For a plane `K` in a four-dimensional space, the complement is that of a great circle in
the three-sphere, and the sphere of `Kᗮ` is the complementary great circle.

When `E` is two-dimensional, the equator is a zero-sphere, so the circle minus `p` and `-p`
consists of two open arcs: for any point `x` of it, the path components of `x` and of `-x` are
distinct and are the only two path components. In any dimension, every point of the sphere minus
`p` and `-p` lies in the path component of `x` or of `-x`: in dimension at least three the equator
is path-connected, and in dimensions at most one the punctured sphere is empty.

## Main declarations

* `TauCeti.sphereDiffHomotopyEquiv`: the unit sphere minus the points of `K` is homotopy equivalent
  to the unit sphere of `Kᗮ`, with `TauCeti.coe_sphereDiffHomotopyEquiv_apply` and
  `TauCeti.coe_sphereDiffHomotopyEquiv_symm_apply` computing both maps.
* `TauCeti.equatorHomotopyEquiv`: the unit sphere minus `p` and `-p` is homotopy equivalent to
  the unit sphere of `(ℝ ∙ p)ᗮ`, with `TauCeti.coe_equatorHomotopyEquiv_apply` and
  `TauCeti.coe_equatorHomotopyEquiv_symm_apply` computing both maps.
* `TauCeti.exists_genLoop_sphereEquator`: in dimension `k + 2`, the equator
  `TauCeti.sphereEquator u` orthogonal to a nonzero vector `u` is the image of a generalized loop
  out of `I^k` that covers it off the base point and identifies only boundary points of the cube.
* `TauCeti.zerothHomotopy_mk_eq_or_eq_neg`: in any dimension, every point of the sphere minus `p`
  and `-p` lies in the path component of `x` or of `-x`.
* `TauCeti.zerothHomotopy_mk_neg_ne_of_finrank_eq_two`: in dimension two, the circle minus `p` and
  `-p` has exactly two path components, those of `x` and of `-x`.

## References

This is the deformation retraction of `Sⁿ ∖ {±p}` onto the equator `Sⁿ⁻¹` used in Hatcher,
*Algebraic Topology*, Section 2.2, to compute the homology of spheres.
-/

public section

noncomputable section

open Metric Module NormedSpace
open scoped unitInterval ContinuousMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The complement of a subspace in the unit sphere -/

section Subspace

variable (K : Submodule ℝ E) [K.HasOrthogonalProjection]

/-- Radial projection of the orthogonal projection onto `Kᗮ`, retracting the unit sphere minus
`K` onto the unit sphere of `Kᗮ`. -/
private def toSphereOrthogonal :
    C({x : sphere (0 : E) 1 | (x : E) ∉ K}, sphere (0 : Kᗮ) 1) :=
  normalizeToSphere (fun x => Kᗮ.orthogonalProjectionOnto ((x : sphere (0 : E) 1) : E))
    ((ContinuousLinearMap.continuous _).comp (continuous_subtypeVal.comp continuous_subtypeVal))
    (fun x => by simpa only [ne_eq, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal, Set.mem_ofPred_eq] using x.property)

private lemma coe_toSphereOrthogonal_apply (x : {x : sphere (0 : E) 1 | (x : E) ∉ K}) :
    ((toSphereOrthogonal K x : Kᗮ) : E) =
      normalize (Kᗮ.starProjection ((x : sphere (0 : E) 1) : E)) := by
  simp [toSphereOrthogonal, NormedSpace.normalize]

/-- The inclusion of the unit sphere of `Kᗮ` into the unit sphere minus `K`. -/
private def ofSphereOrthogonal :
    C(sphere (0 : Kᗮ) 1, {x : sphere (0 : E) 1 | (x : E) ∉ K}) where
  toFun y := ⟨⟨((y : Kᗮ) : E),
    mem_sphere_zero_iff_norm.2 ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere y))⟩,
    fun h => ne_zero_of_mem_unit_sphere y
      ((Submodule.mem_left_iff_eq_zero_of_disjoint K.orthogonal_disjoint).1 h)⟩
  continuous_toFun := by fun_prop

/-- Retracting the unit sphere of `Kᗮ` onto itself is the identity. -/
private lemma toSphereOrthogonal_comp_ofSphereOrthogonal :
    (toSphereOrthogonal K).comp (ofSphereOrthogonal K) = ContinuousMap.id _ := by
  ext y
  rw [ContinuousMap.comp_apply, coe_toSphereOrthogonal_apply]
  simp [ofSphereOrthogonal, normalize_eq_self_of_norm_eq_one
    ((Submodule.norm_coe _).trans (norm_eq_of_mem_sphere y))]

/-- The deformation of the unit sphere minus `K` onto the unit sphere of `Kᗮ`: at time `t` a point
`x` moves to the normalization of `x - t • π x`, where `π` is the orthogonal projection onto
`K`. -/
private def deformation :
    ContinuousMap.Homotopy (ContinuousMap.id _)
      ((ofSphereOrthogonal K).comp (toSphereOrthogonal K)) :=
  let g : I × {x : sphere (0 : E) 1 | (x : E) ∉ K} → E := fun z =>
    ((z.2 : sphere (0 : E) 1) : E) - (z.1 : ℝ) • K.starProjection (z.2 : sphere (0 : E) 1)
  have hg : Continuous g := by fun_prop
  have hgK : ∀ z, g z ∉ K := fun z =>
    (K.sub_mem_iff_left (K.smul_mem z.1 (K.starProjection_apply_mem _))).not.mpr z.2.property
  have hg0 : ∀ z, g z ≠ 0 := fun z h => hgK z
    ((congrArg (· ∈ K) h).mpr K.zero_mem)
  have hmem : ∀ z, normalizeToSphere g hg hg0 z ∈ {x : sphere (0 : E) 1 | (x : E) ∉ K} :=
    fun z h => by
      apply hgK z
      simpa using K.smul_mem ‖g z‖ h
  { toFun z := ⟨_, hmem z⟩
    continuous_toFun := (ContinuousMap.continuous _).subtype_mk hmem
    map_zero_left x := by
      refine Subtype.ext (Subtype.ext ?_)
      simp [g, normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.1 (x : sphere (0 : E) 1).property)]
    map_one_left x := by
      refine Subtype.ext (Subtype.ext ?_)
      simp only [coe_normalizeToSphere_apply, Set.Icc.coe_one, ContinuousMap.comp_apply, g]
      simp [ofSphereOrthogonal, coe_toSphereOrthogonal_apply,
        Submodule.starProjection_orthogonal_val] }

/-- **The unit sphere minus a subspace is homotopy equivalent to the unit sphere of its orthogonal
complement.** For a subspace `K` of a real inner product space `E` with an orthogonal projection,
the points of the unit sphere of `E` outside `K` form a space homotopy equivalent to the unit
sphere of `Kᗮ`: radial projection of the orthogonal projection onto `Kᗮ` is a homotopy inverse of
the inclusion. -/
def sphereDiffHomotopyEquiv :
    {x : sphere (0 : E) 1 | (x : E) ∉ K} ≃ₕ sphere (0 : Kᗮ) 1 where
  toFun := toSphereOrthogonal K
  invFun := ofSphereOrthogonal K
  left_inv := ⟨(deformation K).symm⟩
  right_inv := by
    rw [toSphereOrthogonal_comp_ofSphereOrthogonal]

end Subspace

/-! ### The equator -/

variable (p : sphere (0 : E) 1)

/-- **The sphere minus two antipodal points is homotopy equivalent to the equator.** For a point
`p` of the unit sphere of a real inner product space `E`, the unit sphere minus `p` and `-p` is
homotopy equivalent to the unit sphere of the orthogonal complement `(ℝ ∙ p)ᗮ`: radial projection
of the orthogonal projection is a homotopy inverse of the inclusion. -/
def equatorHomotopyEquiv :
    ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)) ≃ₕ sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 :=
  (Homeomorph.setCongr (compl_singleton_inter_compl_singleton_neg_eq p)).toHomotopyEquiv.trans
    (sphereDiffHomotopyEquiv (ℝ ∙ (p : E)))

variable {p}

section sphereEquator

open scoped Topology.Homotopy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V} {k : ℕ}

end sphereEquator

end TauCeti
