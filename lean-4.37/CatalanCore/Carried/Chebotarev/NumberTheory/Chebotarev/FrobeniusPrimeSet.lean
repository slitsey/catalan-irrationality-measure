/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.RamifiedPrimes
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.ArtinSymbol
import CatalanCore.Carried.Chebotarev.RingTheory.Unramified.AlgEquiv

set_option autoImplicit true

public section

open Ideal
open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

variable (K L) in
/-- **The primes of `K` with Artin class `C` in `L`.** A height-one prime `𝔭` of `𝓞 K` belongs to
`frobeniusPrimeSet K L C` when `𝔭` is unramified in `L` — so that `artinSymbol` is applicable —
and its Artin class is `C`.

The unramifiedness proof is packaged existentially rather than assumed, because `artinSymbol`
takes it as an argument and no value is assigned at a ramified prime. See
`mem_frobeniusPrimeSet_iff_artinSymbol_eq` for the form used once such a proof is available. -/
def frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 K) Q, artinSymbol 𝔭.asIdeal hur = C}

/-- Membership in `frobeniusPrimeSet`, unfolded. Downstream files should open the definition
through this lemma rather than through defeq. -/
@[simp]
theorem mem_frobeniusPrimeSet_iff {𝔭 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses (L ≃ₐ[K] L)} :
    𝔭 ∈ frobeniusPrimeSet K L C ↔
      ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q, artinSymbol 𝔭.asIdeal hur = C :=
  Iff.rfl

/-- Every prime lies in the unique Frobenius fibre of the trivial extension. -/
theorem mem_frobeniusPrimeSet_self (𝔭 : HeightOneSpectrum (𝓞 K))
    (C : ConjClasses (K ≃ₐ[K] K)) : 𝔭 ∈ frobeniusPrimeSet K K C := by
  rw [mem_frobeniusPrimeSet_iff]
  have : Subsingleton (ConjClasses (K ≃ₐ[K] K)) := Quot.Subsingleton
  refine ⟨?_, Subsingleton.elim _ _⟩
  intro Q _ _
  -- Specify the localization algebra to avoid the ring-of-integers self-algebra diamond.
  exact inferInstanceAs (Algebra.FormallyUnramified (𝓞 K) (Localization Q.primeCompl))

/-- The unique Frobenius fibre of the trivial extension is the whole spectrum:
`frobeniusPrimeSet K K C = Set.univ`. -/
@[simp] theorem _root_.TauCeti.NumberField.Chebotarev.frobeniusPrimeSet_self
    (C : ConjClasses (K ≃ₐ[K] K)) : frobeniusPrimeSet K K C = Set.univ :=
  Set.eq_univ_of_forall fun 𝔭 ↦ mem_frobeniusPrimeSet_self 𝔭 C

/-- **Proof-independence.** Once an unramifiedness proof `hur` is available, membership in
`frobeniusPrimeSet K L C` is the plain equation `artinSymbol 𝔭.asIdeal hur = C`: the existential
in the definition may be instantiated at `hur`, whatever proof it was introduced with.

Membership in `frobeniusPrimeSet K L C` is therefore independent of the unramifiedness proof used
to test it. -/
theorem mem_frobeniusPrimeSet_iff_artinSymbol_eq {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (C : ConjClasses (L ≃ₐ[K] L)) :
    𝔭 ∈ frobeniusPrimeSet K L C ↔ artinSymbol 𝔭.asIdeal hur = C :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hur, h⟩⟩


/-- A member of `frobeniusPrimeSet K L C` is unramified in `L`. -/
theorem isUnramifiedAt_of_mem_frobeniusPrimeSet {𝔭 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses (L ≃ₐ[K] L)} (h : 𝔭 ∈ frobeniusPrimeSet K L C)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  (mem_frobeniusPrimeSet_iff.mp h).elim fun hur _ ↦ hur Q

/-- No ramified prime carries an Artin class: the fibres avoid `ramifiedPrimes K L`. -/
theorem frobeniusPrimeSet_subset_compl_ramifiedPrimes (C : ConjClasses (L ≃ₐ[K] L)) :
    frobeniusPrimeSet K L C ⊆ (↑(ramifiedPrimes K L))ᶜ := fun 𝔭 h hmem ↦
  (mem_ramifiedPrimes_iff 𝔭).mp (Finset.mem_coe.mp hmem) fun Q _ _ ↦
    isUnramifiedAt_of_mem_frobeniusPrimeSet h Q

/-- **A Frobenius witnesses membership.** If `σ` is an arithmetic Frobenius at a prime `Q` of
`𝓞 L` above an unramified `𝔭`, then `𝔭` lies in the fibre of the class of `σ`. -/
theorem mem_frobeniusPrimeSet_mk_of_isArithFrobAt {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭.asIdeal] {σ : L ≃ₐ[K] L}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) :=
  ⟨hur, artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q σ hσ⟩

/-- **Every representative is realized.** If `𝔭` lies in the fibre of the class of `σ`, then `σ`
itself — not merely some conjugate of it — is an arithmetic Frobenius at some prime of `𝓞 L`
above `𝔭`. -/
theorem exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk {𝔭 : HeightOneSpectrum (𝓞 K)}
    {σ : L ≃ₐ[K] L} (h : 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) :
    ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.val := by
  obtain ⟨hur, hC⟩ := mem_frobeniusPrimeSet_iff.mp h
  exact exists_isArithFrobAt_of_artinSymbol_eq_mk 𝔭.asIdeal hur hC



section IsoOfExtensions

variable {L' : Type*} [Field L'] [NumberField L'] [Algebra K L'] [IsGalois K L']


end IsoOfExtensions

section RestrictNormal

variable {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  [IsGalois K M]

/-- **Fibres shrink along restriction to a normal subextension.** For a tower `L / M / K` with
`M / K` Galois, a prime in the fibre of `C` over `L` lies in the fibre over `M` of the restriction
of `C`. Unramifiedness in `M` is part of the conclusion, not a hypothesis.

This is `artinSymbol_map_restrictNormalHom` read on fibres: restriction takes no power. -/
theorem frobeniusPrimeSet_subset_map_restrictNormalHom (C : ConjClasses (L ≃ₐ[K] L)) :
    frobeniusPrimeSet K L C ⊆
      frobeniusPrimeSet K M (ConjClasses.map (AlgEquiv.restrictNormalHom M) C) := by
  rintro 𝔭 ⟨hur, rfl⟩
  exact ⟨_, (artinSymbol_map_restrictNormalHom 𝔭.asIdeal hur).symm⟩

end RestrictNormal






end NumberField.Chebotarev
