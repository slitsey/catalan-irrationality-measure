/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Chris Birkbeck
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Finiteness

set_option autoImplicit true

public section

namespace TauCeti.IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {s : Set E}






/-- **The compositum step.** If a set `t` generates `M` over `L`, then inside `M` the
compositum of `K(t)` with the image of `L` is all of `M`, for any base field `K` of the
tower. This is the input to Mathlib's compositum engines
(`IntermediateField.fixingSubgroup_sup`, `IntermediateField.normal_sup`). The single-generator
case `t = {ζ}` is the one the cyclotomic compositum uses; it is obtained by specialisation. -/
theorem adjoin_sup_fieldRange_eq_top (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] {t : Set M}
    (hadj : IntermediateField.adjoin L t = ⊤) :
    IntermediateField.adjoin K t ⊔ (IsScalarTower.toAlgHom K L M).fieldRange = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  have hx : x ∈ IntermediateField.adjoin L t := hadj ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction L (fun y hy ↦ ?_) (fun r ↦ ?_)
    (fun a b _ _ ha hb ↦ add_mem ha hb) (fun a _ ha ↦ inv_mem ha)
    (fun a b _ _ ha hb ↦ mul_mem ha hb) hx
  · exact le_sup_left (α := IntermediateField K M) (IntermediateField.subset_adjoin K t hy)
  · exact le_sup_right (α := IntermediateField K M) ⟨r, rfl⟩







section FractionRing

variable {A K L : Type*} [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L]
  [IsScalarTower A K L] [IsFractionRing A K]




end FractionRing

section AlgebraGenerators

variable {R S K L : Type*} [CommSemiring R] [CommSemiring S] [Field K] [Field L]
  [Algebra R S] [Algebra R K] [Algebra R L] [Algebra S L] [Algebra K L]
  [IsScalarTower R S L] [IsScalarTower R K L]


end AlgebraGenerators

variable {R S K L : Type*} [CommSemiring R] [CommRing S] [Field K] [Field L] [Algebra R S]
  [Algebra R K] [Algebra R L] [Algebra S L] [Algebra K L] [IsScalarTower R S L]
  [IsScalarTower R K L] [IsFractionRing S L]





end TauCeti.IntermediateField
