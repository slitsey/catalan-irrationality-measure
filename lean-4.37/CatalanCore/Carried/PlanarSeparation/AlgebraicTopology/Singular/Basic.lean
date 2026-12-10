/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import CatalanCore.Carried.PlanarSeparation.Geometry.Convex.ConvexSpace.Topology

/-!
# Singular chain complexes

Facet restriction is `ContinuousMap.simplexFace`, composition with the facet inclusion
`Convexity.StdSimplex.faceInclusion`, which is the map of the coface map `SimplexCategory.δ`
(`Convexity.StdSimplex.map_δ_eq_faceInclusion`); `TopCat.toSSetObjEquiv_symm_δ` identifies it with
the actual simplicial face.

This module relates the singular-chain functor to the chain map induced by a map of singular
simplicial sets, and the singular homology functor to the simplicial homology of the singular
simplicial set and the map it induces, also applied to a class
(`TauCeti.singularHomologyFunctor_obj_map_hom_apply`), and likewise for a change of coefficients
(`TauCeti.singularHomologyFunctor_map_app_hom_apply`). It also exposes additivity of the
coefficient homology functor, inherited from the singular-chain and homology functors.
It records restriction along subspace inclusions (`TopCat.chainComplexMap_f_comp_subtypeVal`)
without requiring the small-chain subdivision theory.
It also records the degree-zero component of Mathlib's identification of the singular chains of
a totally disconnected space with an alternating constant complex
(`TauCeti.ιChainComplex_singularChainComplexFunctorIsoOfTotallyDisconnectedSpace_hom_f_zero`),
and the vanishing of the singular homology of the empty space
(`TauCeti.isZero_singularHomology_of_isEmpty`).
Applied to a class, the homology map induced by a composite of continuous maps is the composite of
the homology maps (`ContinuousMap.homologyMap_comp_apply`).
A commuting square of continuous maps gives a commuting square of homology maps
(`TauCeti.homologyMap_toSSet_ofHom_comp_comm`). With coefficients in a module, coefficient
morphisms commute with the maps induced by continuous maps
(`TauCeti.homologyMap_chainComplexFunctor_map_apply`).
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe w v u

namespace ContinuousMap

open Convexity

end ContinuousMap

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- The singular homology functor with coefficients in `R` evaluates on a space `X` to the
simplicial homology of its singular simplicial set `TopCat.toSSet.obj X`. -/
lemma singularHomologyFunctor_obj_obj_eq_toSSet_homology [CategoryWithHomology C] (n : ℕ)
    (X : TopCat.{w}) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X =
      (TopCat.toSSet.obj X).homology R n := rfl

/-- **The singular homology of the empty space vanishes** in every degree, for arbitrary
coefficients: there are no singular simplices, so the singular chain complex is zero. -/
theorem isZero_singularHomology_of_isEmpty [CategoryWithHomology C] (X : TopCat.{w}) [IsEmpty X]
    (n : ℕ) : IsZero (((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X) := by
  have : (TopCat.toSSet.obj X).HasDimensionLT 0 :=
    (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ ↦
      isEmptyElim (TopCat.toSSetObj₀Equiv σ)
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    ((TopCat.toSSet.obj X).isZero_chainComplex R)

section ModuleCat

end ModuleCat

end TauCeti

namespace ContinuousMap

variable {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end ContinuousMap

namespace Convexity.StdSimplex

end Convexity.StdSimplex

namespace TopCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {R : C} {X : TopCat.{w}}

end TopCat

namespace AlgebraicTopology

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

end AlgebraicTopology
