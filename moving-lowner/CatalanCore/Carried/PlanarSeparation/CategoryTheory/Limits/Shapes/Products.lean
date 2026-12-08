/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int

/-!
# Split maps between (co)products, and cokernels of maps between coproducts

## Products of split epimorphisms are split

A product `Limits.Pi.map p : ∏ᶜ f ⟶ ∏ᶜ g` of split epimorphisms `p b : f b ⟶ g b`, indexed by a
type of any size, is a split epimorphism, with section the product of the sections
(`TauCeti.isSplitEpi_piMap`). Unlike `CategoryTheory.Limits.Pi.map_epi`, this needs no finiteness
and no biproducts; it is how products of skyscraper presheaves are shown to be flasque.

## Naturality of the coproduct comparison

For a functor `G`, the comparison map `sigmaComparison G f : ∐ (G ∘ f) ⟶ G (∐ f)` is natural with
respect to maps of families: it commutes with `Sigma.map p` on both sides
(`TauCeti.sigmaComparison_map_sigmaMap`). Mathlib states the analogous fact for `Sigma.desc`.

## Reindexing a coproduct along an injection is split

Let `X : I → C` be a family of objects of a category with zero morphisms, and let `f : J → I` be
injective.  When both coproducts exist, reindexing along `f` gives a map
`∐ (fun j ↦ X (f j)) ⟶ ∐ X`, and this file shows that it is a split monomorphism
(`TauCeti.isSplitMono_sigmaMap'`): the retraction sends the summand indexed by `f j` back to the
one indexed by `j`, and kills the summands indexed outside the range of `f`.  The index types may
live in any universes, and no other coproducts are needed.

Mathlib's `CategoryTheory.Limits.MonoCoprod.mono_map'_of_injective` proves the same map is a
monomorphism in a category satisfying `MonoCoprod`; the splitting below needs zero morphisms
instead, and is the stronger statement in the situations where both apply.

Dually, reindexing a product `∏ X ⟶ ∏ (fun j ↦ X (f j))` along an injective `f` is a split
epimorphism (`TauCeti.isSplitEpi_piMap'`): the section extends by zero on the factors indexed
outside the range of `f`.

Chain complexes built as coproducts over a set of simplices, singular or simplicial, get their
degreewise splittings this way: for a pair of spaces the singular simplices of the subspace form a
subset of those of the ambient space, so the short exact sequence of chains of the pair is split in
each degree, and therefore stays exact after applying a contravariant `Hom(-, M)`.

## The kernel of the codiagonal

Let `R` be an object of a preadditive category, and let `ι` be a type with a
distinguished element `i₀`.  The codiagonal `Sigma.desc (fun _ ↦ 𝟙 R) : ∐ (fun _ : ι ↦ R) ⟶ R`,
the identity on every summand, is a split epimorphism with section the inclusion of the summand
`i₀`, and its kernel is the coproduct of the summands indexed by `i ≠ i₀`, embedded through the
differences `ι_i - ι_{i₀}` of coproduct inclusions (`TauCeti.sigmaιSubι`).  The short complex
`∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` is split (`TauCeti.sigmaDescIdSplitting`), which identifies the kernel
of the codiagonal with `∐_{i ≠ i₀} R` (`TauCeti.kernelSigmaDescIdIso`).

Reduced homology in degree zero is the kernel of an augmentation of this form, so this identifies
it with a coproduct indexed by the path components other than that of a chosen basepoint.

## Cokernels commute with coproducts

In a category with zero morphisms, let `f i : X i ⟶ Y i` be a family of morphisms with cokernels
`c i`, and let `g : ∐ X ⟶ ∐ Y` be the morphism between coproducts induced by the `f i`.  A cokernel
of `g` is then a coproduct of the cokernels `c i`, with legs induced by the coproduct inclusions
(`TauCeti.isColimitCofanMkCokernelCofork`).  The relative chains of a pair are the cokernel of the
map from the chains of the subspace to those of the ambient space, so this is how additivity
passes from absolute to relative chains.

## `𝟙 - τ` on a coproduct over a free `ℤ`-set is split

Let `e` be a permutation of a type `S`, and suppose some height `h : S → ℤ` satisfies
`h (e s) = h s + 1`, so that `e` generates a free action of `ℤ` on `S`.  On a coproduct
`⨁_S R` of copies of one object of a preadditive category, let `t` send the summand of `s` to the
summand of `e s`.  Then `𝟙 - t` is a split monomorphism (`TauCeti.isSplitMono_id_sub`).  The
retraction `TauCeti.shiftRetraction` telescopes along each orbit, from height `0` to the summand
at hand.  This is why the chains of an infinite cyclic cover inject into themselves under
`𝟙 - τ_*`, for the deck transformation `τ`.

## Coproducts of families with finite support

In a category with zero morphisms and finite coproducts, a family of objects indexed by an
arbitrary type has a coproduct as soon as only finitely many of its objects are nonzero
(`TauCeti.hasCoproduct_of_finite_setOf_not_isZero`): the coproduct of the nonzero objects is a
coproduct of the whole family. This is how a bounded complex has coproducts over the infinitely
many degrees in a residue class, as used by its periodic compression.

## Coproducts with a single non-initial summand, reindexing, and iterated decompositions

If every summand of a coproduct other than the one indexed by `i` is an initial object, the
inclusion of the summand `i` is an isomorphism (`Cofan.IsColimit.isIso_inj_of_isInitial`). This
computes a Day convolution of symmetric sequences with a symmetric sequence concentrated in level
zero, whose wedge decomposition has a single summand that is not the point.

Reindexing a colimit cofan along an equivalence of index types and summand isomorphisms yields a
colimit cofan (`Cofan.isColimitOfEquiv`), and a cofan whose summands each decompose as coproducts
is a colimit whenever the resulting sigma-indexed cofan is a colimit
(`Cofan.isColimitOfIsColimitSigma`, converse to `Cofan.isColimitTrans`).
-/

public section

open CategoryTheory Limits

namespace TauCeti

section PiMap

variable {C : Type*} [Category* C] {β : Type*} {f g : β → C} [HasProduct f] [HasProduct g]

end PiMap

section SigmaComparison

variable {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {β : Type*} {f g : β → C}
  [HasCoproduct f] [HasCoproduct g] [HasCoproduct fun b ↦ G.obj (f b)]
  [HasCoproduct fun b ↦ G.obj (g b)]

end SigmaComparison

section Reindex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I J : Type*}

end Reindex

noncomputable section Codiagonal

variable {C : Type*} [Category* C] [Preadditive C] (R : C) {ι : Type*} (i₀ : ι)
  [HasCoproduct fun _ : ι ↦ R] [HasCoproduct fun _ : {i // i ≠ i₀} ↦ R]

/-- The morphism `∐_{i ≠ i₀} R ⟶ ∐_ι R` whose component at `i` is the difference `ι_i - ι_{i₀}`
of coproduct inclusions.  It is a kernel of the codiagonal `∐_ι R ⟶ R`
(`TauCeti.isKernelSigmaιSubι`). -/
def sigmaιSubι : (∐ fun _ : {i // i ≠ i₀} ↦ R) ⟶ ∐ fun _ : ι ↦ R :=
  Sigma.desc fun i ↦ Sigma.ι (fun _ : ι ↦ R) i.val - Sigma.ι (fun _ : ι ↦ R) i₀

@[reassoc (attr := simp)]
lemma ι_sigmaιSubι (i : {i // i ≠ i₀}) :
    Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) i ≫ sigmaιSubι R i₀ =
      Sigma.ι (fun _ : ι ↦ R) i.val - Sigma.ι (fun _ : ι ↦ R) i₀ :=
  Sigma.ι_comp_desc _ _

/-- The differences of coproduct inclusions are killed by the codiagonal. -/
@[reassoc (attr := simp)]
lemma sigmaιSubι_desc_id : sigmaιSubι R i₀ ≫ Sigma.desc (fun _ ↦ 𝟙 R) = 0 := by
  ext i
  simp [Preadditive.sub_comp]

open scoped Classical in
/-- The retraction of `TauCeti.sigmaιSubι`: the identity on the summands indexed by `i ≠ i₀` and
zero on the summand indexed by `i₀`. -/
def sigmaιSubιRetraction : (∐ fun _ : ι ↦ R) ⟶ ∐ fun _ : {i // i ≠ i₀} ↦ R :=
  Sigma.desc fun i ↦ if h : i = i₀ then 0 else Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) ⟨i, h⟩

@[reassoc (attr := simp)]
lemma ι_sigmaιSubιRetraction_of_ne {i : ι} (h : i ≠ i₀) :
    Sigma.ι (fun _ : ι ↦ R) i ≫ sigmaιSubιRetraction R i₀ =
      Sigma.ι (fun _ : {i // i ≠ i₀} ↦ R) ⟨i, h⟩ := by
  simp [sigmaιSubιRetraction, h]

@[reassoc (attr := simp)]
lemma ι_sigmaιSubιRetraction_self :
    Sigma.ι (fun _ : ι ↦ R) i₀ ≫ sigmaιSubιRetraction R i₀ = 0 := by
  simp [sigmaιSubιRetraction]

/-- The short complex `∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` formed by the differences of coproduct
inclusions and the codiagonal. -/
abbrev sigmaDescIdShortComplex : ShortComplex C :=
  ShortComplex.mk (sigmaιSubι R i₀) (Sigma.desc fun _ ↦ 𝟙 R) (sigmaιSubι_desc_id R i₀)

/-- The short complex `∐_{i ≠ i₀} R ⟶ ∐_ι R ⟶ R` is split: the inclusion of the summand `i₀`
sections the codiagonal, and `TauCeti.sigmaιSubιRetraction` retracts the differences. -/
def sigmaDescIdSplitting : (sigmaDescIdShortComplex R i₀).Splitting where
  r := sigmaιSubιRetraction R i₀
  s := Sigma.ι (fun _ : ι ↦ R) i₀
  f_r := by
    ext ⟨i, hi⟩
    simp [Preadditive.sub_comp, hi]
  s_g := by simp
  id := by
    ext i
    by_cases h : i = i₀
    · subst h
      simp
    · simp [Preadditive.comp_add, h]

/-- The differences of coproduct inclusions form a kernel of the codiagonal: a morphism killed by
the codiagonal lifts through the retraction `TauCeti.sigmaιSubιRetraction`.  Unlike
`CategoryTheory.ShortComplex.Splitting.fIsKernel`, this needs no zero object. -/
def isKernelSigmaιSubι :
    IsLimit (KernelFork.ofι (sigmaιSubι R i₀) (sigmaιSubι_desc_id R i₀)) :=
  KernelFork.IsLimit.ofι _ _ (fun x _ ↦ x ≫ (sigmaDescIdSplitting R i₀).r)
    (fun x hx ↦ by
      -- `r ≫ f + g ≫ s = 𝟙`, and `x ≫ g = 0` kills the second summand.
      simpa [Preadditive.comp_add, reassoc_of% hx] using x ≫= (sigmaDescIdSplitting R i₀).id)
    (fun x _ m hm ↦ by
      -- `f ≫ r = 𝟙`, so `m = m ≫ f ≫ r = x ≫ r`.
      simpa [← hm] using m ≫= (sigmaDescIdSplitting R i₀).f_r.symm)

/-- The kernel of the codiagonal `∐_ι R ⟶ R` is the coproduct of the copies of `R` indexed by
`i ≠ i₀`. -/
def kernelSigmaDescIdIso [HasKernel (Sigma.desc fun _ : ι ↦ 𝟙 R)] :
    kernel (Sigma.desc fun _ : ι ↦ 𝟙 R) ≅ ∐ fun _ : {i // i ≠ i₀} ↦ R :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel _) (isKernelSigmaιSubι R i₀)

end Codiagonal

section Cokernel

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {X Y : ι → C}
  {f : ∀ i, X i ⟶ Y i} {c : ∀ i, CokernelCofork (f i)} (hc : ∀ i, IsColimit (c i))
  {cX : Cofan X} (hX : IsColimit cX) {cY : Cofan Y} (hY : IsColimit cY) {g : cX.pt ⟶ cY.pt}
  (hg : ∀ i, cX.inj i ≫ g = f i ≫ cY.inj i) {c' : CokernelCofork g} (hc' : IsColimit c')
  (φ : ∀ i, (c i).pt ⟶ c'.pt) (hφ : ∀ i, (c i).π ≫ φ i = cY.inj i ≫ c'.π)

end Cokernel

noncomputable section Shift

variable {C : Type*} [Category* C] [Preadditive C] {S : Type*} {R : C}
  {c : Cofan fun _ : S ↦ R} (hc : IsColimit c) (e : Equiv.Perm S) (h : S → ℤ)

variable {e h}

end Shift

section FiniteSupport

variable {C : Type*} [Category* C] [HasFiniteCoproducts C]

end FiniteSupport

end TauCeti

namespace CategoryTheory.Limits.Cofan

namespace IsColimit

end IsColimit

end CategoryTheory.Limits.Cofan
