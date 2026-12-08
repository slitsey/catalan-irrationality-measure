/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import CatalanCore.Carried.PlanarSeparation.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Abel

/-!
# Naturality of singular simplices

`TopCat.toSSetObjEquiv_μ_apply` evaluates the native product of singular simplices, and
`TopCat.toSSetObjEquiv_yonedaEquiv_symm_app` evaluates a classified simplex in every universe.

The identification of singular simplices with continuous maps from standard simplices commutes
with continuous maps, which act by postcomposition; in particular, so does the identification of
points with singular zero-simplices. A face of the singular simplex of a map is the singular
simplex of any map agreeing with it on the facet (`TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq`), and
faces of singular simplices obtained by precomposition with affine simplices are expressed in
terms of their vertex maps.
This transfers naturality of simplicial vertex classes to singular homology, giving naturality
of the basepoint section of the augmentation in `TauCeti.singularHomology₀Section_naturality`.
Along an inducing map, a singular simplex of the target is induced from the source exactly when
its image lies in the range (`Topology.IsInducing.mem_range_toSSet_map_app_iff`).

Singular `1`-simplices are paths: a map from the unit interval gives a singular `1`-simplex
(`TauCeti.TopCat.simplex₁`) along the parametrization `Convexity.StdSimplex.homeomorphI` of the
standard `1`-simplex, with faces its endpoints, and conversely a singular `1`-simplex is a path
from its first to its last vertex (`TauCeti.TopCat.path₁`).

A morphism `Δ[m] ⟶ Sing X` is determined by its underlying continuous map
(`TauCeti.TopCat.hom_ext_stdSimplex`), its faces are its restrictions to the facets
(`TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_δ_comp_apply`), and the constant morphism at a point
is the constant map (`TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_const_apply`).

Dually, the unit of the adjunction `sSetTopAdj` gives every `n`-simplex `x` of a simplicial set `X`
a continuous map from the standard simplex to the realization `|X|`; its value at the barycentric
coordinates `w` is the point `SSet.toTopObjMk x w`. These points are natural in `X` and in the
simplex, and continuous maps out of `|X|` are determined by their values on them
(`SSet.toTop_hom_ext`). In particular, the singular simplices of the unit interval given by the
simplices `⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]` through `SSet.stdSimplex.toSSetObjI` are affine in barycentric
coordinates (`SSet.stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app`).
-/

public section

open CategoryTheory Simplicial Convexity

universe u

namespace TauCeti.TopCat

/-- The map of singular simplicial sets induced by a continuous map acts on singular simplices
by postcomposition. -/
@[simp]
lemma toSSetObjEquiv_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    Y.toSSetObjEquiv n ((TopCat.toSSet.map f).app n σ) =
      (ConcreteCategory.hom f).comp (X.toSSetObjEquiv n σ) := rfl

/-- The map of singular simplicial sets induced by a continuous map sends the singular simplex
of a continuous map `g` from a standard simplex to that of its composite with the map. -/
@[simp]
lemma toSSet_map_app_toSSetObjEquiv_symm {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (g : C(StdSimplex ℝ (Fin (n.unop.len + 1)), X)) :
    (TopCat.toSSet.map f).app n ((X.toSSetObjEquiv n).symm g) =
      (Y.toSSetObjEquiv n).symm ((ConcreteCategory.hom f).comp g) := rfl

/-- Precomposing a singular simplex with the affine simplex with vertices `v`, and then with
the inclusion of a facet, is precomposing it with the affine simplex with the restricted vertices.
-/
@[simp]
lemma δ_toSSetObjEquiv_symm_comp_affineMapMk {X : TopCat.{u}} {m n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) (v : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ k ((X.toSSetObjEquiv _).symm
        (σ.comp (StdSimplex.continuousAffineMapMk v))) =
      (X.toSSetObjEquiv _).symm (σ.comp
        (StdSimplex.continuousAffineMapMk (v ∘ k.succAbove))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp [StdSimplex.affineMapMk_apply]

/-- Precomposing a facet of a singular simplex with the affine simplex with vertices `v` is
precomposing the singular simplex with the affine simplex with the pushed-forward vertices. -/
@[simp]
lemma toSSetObjEquiv_symm_comp_affineMapMk_δ {X : TopCat.{u}} {m n : ℕ}
    (σ : TopCat.toSSet.obj X _⦋m + 1⦌)
    (v : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 2)) :
    (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ j σ)).comp
        (StdSimplex.continuousAffineMapMk v)) =
      (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ σ).comp
        (StdSimplex.continuousAffineMapMk (StdSimplex.map j.succAbove ∘ v))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  have h := congr($(StdSimplex.comp_affineMapMk (R := ℝ) (StdSimplex.affineMap j.succAbove) v) z)
  simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
    StdSimplex.coe_affineMap] at h
  simp [h]

section OneSimplex

open unitInterval

noncomputable section

variable {X : TopCat.{u}}

end

end OneSimplex

end TauCeti.TopCat

namespace SSet

variable {X Y : SSet.{u}}

end SSet

namespace Topology.IsInducing

open TauCeti.TopCat in
/-- A singular simplex of `X` is induced from `Y` along an inducing map `f : Y ⟶ X` exactly when
its image lies in the range of `f`. -/
lemma mem_range_toSSet_map_app_iff {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsInducing f)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ Set.range ((TopCat.toSSet.map f).app n) ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ Set.range f := by
  constructor
  · rintro ⟨τ, rfl⟩
    rw [toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  · intro h
    choose g hg using fun t ↦ h (Set.mem_range_self t)
    have hgc : Continuous g := hf.continuous_iff.mpr (by
      convert (X.toSSetObjEquiv n σ).continuous using 1
      exact funext hg)
    refine ⟨(Y.toSSetObjEquiv n).symm ⟨g, hgc⟩, ?_⟩
    rw [toSSet_map_app_toSSetObjEquiv_symm, Equiv.symm_apply_eq]
    ext t
    exact hg t

end Topology.IsInducing

namespace TopCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Convexity
open scoped Simplicial

end TopCat
