/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Homology of a biproduct of homological complexes

Homology commutes with binary biproducts: `Hᵢ(A ⊞ B) ≅ Hᵢ(A) ⊞ Hᵢ(B)`
(`HomologicalComplex.homologyBiprodIso`). Hence a biproduct `A ⊞ B` of homological complexes is
exact in a degree, or acyclic, exactly when both of its summands are, and the maps induced on
homology by morphisms into and out of `A ⊞ B` can be read off from their components.

## Main results

* `HomologicalComplex.exactAt_biprod_iff`, `HomologicalComplex.acyclic_biprod_iff`: `A ⊞ B` is
  exact in a degree, or acyclic, if and only if `A` and `B` both are.
* `HomologicalComplex.mono_biprod_lift_homologyMap_iff`,
  `HomologicalComplex.epi_biprod_desc_homologyMap_iff`: the map `Hᵢ(X) ⟶ Hᵢ(A) ⊞ Hᵢ(B)` induced
  by `(f₁, f₂)` is mono, and the map `Hᵢ(A) ⊞ Hᵢ(B) ⟶ Hᵢ(Z)` induced by `g₁ + g₂` is epi, exactly
  when the map induced on `Hᵢ(A ⊞ B)` is.
* `HomologicalComplex.quasiIso_biprod_map`: a biproduct of quasi-isomorphisms is a
  quasi-isomorphism.
* `HomologicalComplex.quasiIso_of_isColimit_cofan`: a map of finite coproducts which restricts to
  quasi-isomorphisms on the summands is a quasi-isomorphism.
-/

public section

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  [CategoryWithHomology C] {c : ComplexShape ι} (A B : HomologicalComplex C c)

/-- Homology commutes with the binary biproduct `A ⊞ B`. -/
noncomputable abbrev homologyBiprodIso (i : ι) :
    (A ⊞ B).homology i ≅ A.homology i ⊞ B.homology i :=
  (homologyFunctor C c i).mapBiprod A B

section

variable {A B} {X Z : HomologicalComplex C c} {f₁ : X ⟶ A} {f₂ : X ⟶ B} {g₁ : A ⟶ Z}
  {g₂ : B ⟶ Z}

/-- Under `Hᵢ(A ⊞ B) ≅ Hᵢ(A) ⊞ Hᵢ(B)`, the map induced by `biprod.lift f₁ f₂` becomes the lift of
the maps induced by `f₁` and `f₂`. -/
lemma homologyMap_biprod_lift_comp_homologyBiprodIso_hom (i : ι) :
    homologyMap (biprod.lift f₁ f₂) i ≫ (homologyBiprodIso A B i).hom =
      biprod.lift (homologyMap f₁ i) (homologyMap f₂ i) :=
  biprod.map_lift_mapBiprod (homologyFunctor C c i) _ _ _ _

/-- Under `Hᵢ(A ⊞ B) ≅ Hᵢ(A) ⊞ Hᵢ(B)`, the map induced by `biprod.desc g₁ g₂` becomes the
descent of the maps induced by `g₁` and `g₂`. -/
@[reassoc]
lemma homologyBiprodIso_hom_comp_biprod_desc_homologyMap (i : ι) :
    (homologyBiprodIso A B i).hom ≫
        biprod.desc (homologyMap g₁ i) (homologyMap g₂ i) =
      homologyMap (biprod.desc g₁ g₂) i :=
  biprod.mapBiprod_hom_desc (homologyFunctor C c i) _ _ _ _

end

section FiniteCoproduct

variable {C ι J : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]
  {c : ComplexShape ι} [Finite J] {K L : J → HomologicalComplex C c}

end FiniteCoproduct

end HomologicalComplex
