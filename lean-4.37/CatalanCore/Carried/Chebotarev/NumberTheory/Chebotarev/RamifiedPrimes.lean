/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.RamificationLocus
import CatalanCore.Carried.Chebotarev.NumberTheory.RamificationInertia.Galois
import CatalanCore.Carried.Chebotarev.NumberTheory.RamificationInertia.Tower
import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.PrimesAbove

set_option autoImplicit true

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Only finitely many primes of `K` ramify in `L`.** Each ramified `𝔭` is the contraction of a
ramified prime of `𝓞 L`, and there are finitely many of those.

Private, and stated for the underlying `Set` rather than for `ramifiedPrimes` itself, because its
only role is to *build* that `Finset`; consumers take finiteness from the `Finset` and membership
from `mem_ramifiedPrimes_iff`. The absolute analogue `_root_.NumberField.finite_ramifiedPrimes`
runs the other way round, its `ramifiedPrimes` being a `Set` that the lemma then cuts down. -/
private theorem finite_ramifiedPrimes : {𝔭 : HeightOneSpectrum (𝓞 K) |
    ¬ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q}.Finite := by
  -- `asIdeal` is injective, so it suffices to bound the image of the set in `Ideal (𝓞 K)`.
  refine Set.Finite.of_finite_image ?_ HeightOneSpectrum.asIdeal_injective.injOn
  -- Each ramified `𝔭` is the contraction of a ramified prime of `𝓞 L`, and the ramification
  -- locus of `𝓞 L` over `𝓞 K` is finite.
  refine Set.Finite.subset ((Algebra.finite_compl_unramifiedLocus (𝓞 K) (𝓞 L)).image
    (fun Q : PrimeSpectrum (𝓞 L) ↦ Q.asIdeal.under (𝓞 K))) ?_
  rintro _ ⟨𝔭, h𝔭, rfl⟩
  simp only [Set.mem_ofPred_eq, not_forall] at h𝔭
  obtain ⟨Q, hQp, hQlo, hQnu⟩ := h𝔭
  exact ⟨⟨Q, hQp⟩, hQnu, hQlo.over.symm⟩

/-- **The primes of `K` that ramify in `L`.** The height-one primes `𝔭` of `𝓞 K` for which some
prime of `𝓞 L` over `𝔭` is ramified, collected into a `Finset` by `finite_ramifiedPrimes`.

This is the relative notion; `_root_.NumberField.ramifiedPrimes` is the absolute one, over `ℤ`
and valued in `Set ℕ`. See the module docstring. -/
noncomputable def ramifiedPrimes : Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_ramifiedPrimes K L).toFinset

variable {K L}

/-- The defining condition for membership in `ramifiedPrimes`. -/
@[simp]
theorem mem_ramifiedPrimes_iff (𝔭 : HeightOneSpectrum (𝓞 K)) : 𝔭 ∈ ramifiedPrimes K L ↔
    ¬ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q :=
  Set.Finite.mem_toFinset _

omit [NumberField K] [NumberField L] in
/-- A prime of `L` over a prime `p` of `K` above which every prime of `L` is unramified is
unramified over `K`. -/
theorem isUnramifiedAt_of_under_eq (p : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (R : Ideal (𝓞 L)) [R.IsPrime] [R.LiesOver p.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) R)
    (Q : HeightOneSpectrum (𝓞 L)) (hQp : Q.under (𝓞 K) = p) :
    Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal :=
  haveI : Q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQp).symm⟩
  hur Q.asIdeal


variable {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- **Ramification ascends a tower.** For number fields `K ⊆ L ⊆ M`, a prime of `K` that ramifies
in `L` also ramifies in `M`. Equivalently, a prime unramified in `M` is unramified in every
intermediate field. -/
theorem ramifiedPrimes_subset_ramifiedPrimes : ramifiedPrimes K L ⊆ ramifiedPrimes K M := by
  intro 𝔭
  contrapose
  rw [mem_ramifiedPrimes_iff, mem_ramifiedPrimes_iff, not_not, not_not]
  intro hur P _ _
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 M) hur P

end NumberField.Chebotarev

namespace TauCeti

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


end TauCeti
