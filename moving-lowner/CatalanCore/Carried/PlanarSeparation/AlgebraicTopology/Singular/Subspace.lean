/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Opens
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Singular simplices of subspaces

The singular simplices of a subspace are characterized by the image of their underlying maps.
This identifies the range subcomplex of a subspace inclusion in a singular simplicial set. A
singular simplex whose image lies in an open set `V` corestricts to a singular simplex of `V`
(`TopCat.toSSetObjCodRestrict`), inverse to the map induced by the inclusion of `V`.
-/

public section

open Simplicial CategoryTheory Limits Topology TopologicalSpace

universe u

namespace TopCat

variable {X : TopCat.{u}}

/-- A singular simplex belongs to the range of a subspace inclusion exactly when its image is
contained in the subspace. -/
lemma mem_range_toSSet_subtypeVal_iff (S : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) :
    σ ∈ (SSet.Subcomplex.range
      (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))).obj n ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ S := by
  rw [Subfunctor.range_obj,
    (IsInducing.subtypeVal : IsInducing
      (ofHom (ContinuousMap.subtypeVal S))).mem_range_toSSet_map_app_iff n σ]
  rw [ConcreteCategory.hom_ofHom,
    show Set.range (⇑(ContinuousMap.subtypeVal S)) = S from Subtype.range_coe]

section Opens

variable {V : Opens X} {n : SimplexCategoryᵒᵖ}

end Opens

end TopCat
