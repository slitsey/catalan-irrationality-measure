/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Singular.Reduced
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import CatalanCore.Carried.PlanarSeparation.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.SimplicialSet.TopAdj
public import CatalanCore.Carried.PlanarSeparation.AlgebraicTopology.Singular.Basic
public import CatalanCore.Carried.PlanarSeparation.Topology.Category.TopCat.Subspace
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Singular homology of contractible spaces

A contractible space has the singular homology of a point: its homology vanishes in every positive
degree, and its reduced homology vanishes in every degree; so a constant map, which factors through
a point, induces zero in positive degrees (`TauCeti.singularHomologyFunctor_map_const_eq_zero`).
Every map between contractible spaces therefore induces an isomorphism on singular homology
(`TauCeti.isIso_singularHomologyFunctor_map_of_contractibleSpace`). More generally, when `Z` has
the homology of a point, a map `Y ⟶ Z` is a homology isomorphism exactly when `Y` has the homology
of a point (`TauCeti.isIso_singularHomologyMap_isTerminalPUnit_from_iff`). Likewise, the reduced
connecting morphism of a pair is an isomorphism whenever its ambient space is contractible. For
`TauCeti.diskBoundaryPair n`, this identifies the relative homology of a disk modulo its boundary
with the reduced homology of the boundary sphere.  Dually, the quotient map
`Hₖ₊₁(X) ⟶ Hₖ₊₁(X, A)` is an isomorphism whenever the subspace is contractible
(`TopPair.singularHomologyIsoOfContractibleSpace`); for a point this is
`TauCeti.singularHomologyIsoOfSubsetSingleton : Hₖ₊₁(X) ≅ Hₖ₊₁(X, {x})`. The connecting morphism
`Hₖ₊₁(X, A) ⟶ Hₖ(A)` then vanishes (`TopPair.singularHomologyδ_eq_zero_of_contractibleSpace`).

Coefficients are an object `R` of an abelian category with coproducts, as everywhere in relative
singular homology.

With coefficients in a module `M`, the singular homology of a contractible space is free or
finitely generated when `M` is, it is trivial in positive degrees
(`ModuleCat.subsingleton_singularHomology_of_contractibleSpace`), and over a nontrivial ring it has
the rank of `M` in degree zero (`ModuleCat.finrank_singularHomology_of_contractibleSpace`).

The results follow Hatcher, *Algebraic Topology*, Section 2.1: the vanishing of reduced homology
for contractible spaces after Corollary 2.11 and Example 2.23 for the disk and its boundary sphere.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

section Contractible

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- **The positive-degree singular homology of a contractible space vanishes.**  The identity of
a contractible space is homotopic to a map factoring through a point, whose positive-degree
homology vanishes. -/
theorem isZero_singularHomologyFunctor_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor C n).obj R).obj X) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{w} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  have hpt : IsZero (((singularHomologyFunctor C n).obj R).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R pt hn
  have hid : ((singularHomologyFunctor C n).obj R).map (p ≫ s) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    -- The underlying continuous maps of `p ≫ s` and `𝟙 X` are `ContinuousMap.const X x` and
    -- `ContinuousMap.id X` by definition, so `H.symm` is a homotopy between them.
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := p ≫ s) (g := 𝟙 X)
      H.symm R n
  rw [IsZero.iff_id_eq_zero, ← hid, CategoryTheory.Functor.map_comp, hpt.eq_of_src
    (((singularHomologyFunctor C n).obj R).map s) 0, comp_zero]

variable [HasKernels C]

/-- **The reduced singular homology of a contractible space vanishes in every degree.** -/
theorem isZero_reducedSingularHomologyFunctor_of_contractibleSpace (X : TopCat.{w})
    [ContractibleSpace X] (n : ℕ) :
    IsZero ((reducedSingularHomologyFunctor R n).obj X) := by
  cases n with
  | zero => exact isZero_reducedSingularHomologyFunctor_zero R X
  | succ n =>
    exact (isZero_singularHomologyFunctor_of_contractibleSpace R X n.succ_ne_zero).of_iso
      ((reducedSingularHomologySuccIso R n).app X)

end Contractible

end TauCeti

namespace TopPair

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (P : TopPair.{w}) (R : A)

end TopPair

namespace TauCeti

variable {X : Type w} [TopologicalSpace X]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (n : ℕ)

end TauCeti

namespace ModuleCat

open TauCeti

section Free

variable {k : Type w} [Ring k] (M : ModuleCat.{w} k) (X : TopCat.{w}) [ContractibleSpace X]

end Free

end ModuleCat
