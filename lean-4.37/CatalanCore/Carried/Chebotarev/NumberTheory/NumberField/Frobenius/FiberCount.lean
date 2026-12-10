/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup

set_option autoImplicit true

public section

open scoped NumberField Pointwise
open IsDedekindDomain (HeightOneSpectrum)

namespace Ideal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- **The Frobenius fiber is an orbit of the centralizer.** Let `Q` be a prime of `𝓞 L` above an
ideal `𝔭` of `𝓞 K`, unramified over `𝓞 K`, with `σ` an arithmetic Frobenius at `Q`. Then
the primes above `𝔭` admitting `σ` as a Frobenius are exactly the translates of `Q` by elements
commuting with `σ`.

The Frobenius elements at `τ • Q` are the conjugates `τ σ τ⁻¹`
(`Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj`), so an element of `Gal(L/K)` carries `Q` into
the fiber exactly when conjugation by it fixes `σ`; the translates by such elements lie in the
fiber by `Ideal.exists_isArithFrobAt_smul`. Transitivity of the action on the primes above `𝔭` is
what makes every member of the fiber such a translate. -/
theorem frobenius_fiber_eq_orbit_centralizer (𝔭 : Ideal (𝓞 K)) {σ : L ≃ₐ[K] L}
    (Q : Ideal (𝓞 L)) [IsGalois K L] [Q.IsPrime] [Q.LiesOver 𝔭]
    [Algebra.IsUnramifiedAt (𝓞 K) Q]
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    {P : Ideal (𝓞 L) | ∃ (_ : P.IsPrime) (_ : P.LiesOver 𝔭) (_ : P ≠ ⊥),
        IsArithFrobAt (𝓞 K) σ P}
      = MulAction.orbit (Subgroup.centralizer {σ}) Q := by
  ext P
  constructor
  · rintro ⟨_, _, -, hfrob⟩
    obtain ⟨τ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔭 Q P (L ≃ₐ[K] L)
    have h := (Q.isArithFrobAt_pointwise_smul_iff_eq_conj hσ τ σ).mp hfrob
    exact ⟨⟨τ, Subgroup.mem_centralizer_singleton_iff.mpr (eq_mul_inv_iff_mul_eq.mp h).symm⟩,
      Subgroup.smul_def _ Q⟩
  · rintro ⟨⟨τ, hτ⟩, hP⟩
    simp only [Subgroup.smul_def] at hP
    subst hP
    have hconj : τ * σ * τ⁻¹ = σ := by
      rw [mul_inv_eq_iff_eq_mul, Subgroup.mem_centralizer_singleton_iff.mp hτ]
    exact Ideal.exists_isArithFrobAt_smul hconj ⟨inferInstance, inferInstance, hσ.ne_bot, hσ⟩

/-- **The size of a Frobenius fiber.** At an unramified prime `Q` above an ideal `𝔭` with
arithmetic Frobenius `σ`, the number of primes above `𝔭` admitting `σ` as a Frobenius, times the
order of `σ`, is the order of the centralizer of `σ` in `Gal(L/K)`.

This is the orbit-stabilizer theorem applied to `frobenius_fiber_eq_orbit_centralizer`: the
stabilizer of `Q` in the centralizer is the decomposition group `⟨σ⟩`, of order `orderOf σ`.

Compare `Ideal.frobenius_fiber_card_eq_of_isConj`, which says fibers of conjugate elements have
equal size without saying what that size is. -/
theorem frobenius_fiber_card_mul_orderOf_eq_card_centralizer (𝔭 : Ideal (𝓞 K))
    {σ : L ≃ₐ[K] L} (Q : Ideal (𝓞 L)) [IsGalois K L] [Q.IsPrime] [Q.LiesOver 𝔭]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Nat.card {P : Ideal (𝓞 L) // ∃ (_ : P.IsPrime) (_ : P.LiesOver 𝔭) (_ : P ≠ ⊥),
        IsArithFrobAt (𝓞 K) σ P} * orderOf σ
      = Nat.card (Subgroup.centralizer {σ}) := by
  have hle : Subgroup.zpowers σ ≤ Subgroup.centralizer {σ} :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hstab : MulAction.stabilizer (Subgroup.centralizer {σ}) Q
      = (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer {σ}) := by
    ext τ
    rw [Subgroup.mem_subgroupOf, Q.zpowers_eq_stabilizer_of_isArithFrobAt hσ,
      MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have key := Nat.card_congr
    (MulAction.orbitProdStabilizerEquivGroup (Subgroup.centralizer {σ}) Q)
  rw [Nat.card_prod, hstab, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    Nat.card_zpowers] at key
  have hcard : Nat.card {P : Ideal (𝓞 L) // ∃ (_ : P.IsPrime) (_ : P.LiesOver 𝔭) (_ : P ≠ ⊥),
      IsArithFrobAt (𝓞 K) σ P}
      = Nat.card (MulAction.orbit (Subgroup.centralizer {σ}) Q) :=
    Nat.card_congr (Set.equivOfEq (frobenius_fiber_eq_orbit_centralizer 𝔭 Q hσ))
  rw [hcard]
  exact key

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- The equivalence between the height-one-prime and ideal representations of a Frobenius fiber
above `p`, induced by `HeightOneSpectrum.asIdeal`. -/
noncomputable def frobeniusFiberEquiv
    (p : HeightOneSpectrum (𝓞 K)) (sigma : L ≃ₐ[K] L) :
    {Q : HeightOneSpectrum (𝓞 L) //
        Q.under (𝓞 K) = p ∧ IsArithFrobAt (𝓞 K) sigma Q.asIdeal} ≃
      {Q : Ideal (𝓞 L) // ∃ (_ : Q.IsPrime) (_ : Q.LiesOver p.asIdeal) (_ : Q ≠ ⊥),
        IsArithFrobAt (𝓞 K) sigma Q} := by
  let hdiv : ∀ Q : HeightOneSpectrum (𝓞 L),
      Q.under (𝓞 K) = p ↔
        Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal := fun Q ↦ by
    rw [← Ideal.liesOver_iff_dvd_map Q.isPrime.ne_top]
    exact ⟨fun h ↦ ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩,
      fun h ↦ HeightOneSpectrum.ext h.over.symm⟩
  let domainEquiv :
      {Q : HeightOneSpectrum (𝓞 L) //
          Q.under (𝓞 K) = p ∧ IsArithFrobAt (𝓞 K) sigma Q.asIdeal} ≃
        {Q : {Q : HeightOneSpectrum (𝓞 L) //
            Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal} //
          IsArithFrobAt (𝓞 K) sigma Q.val.asIdeal} :=
    (Equiv.subtypeEquivRight fun Q ↦ and_congr (hdiv Q) Iff.rfl).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  let coreEquiv :
      {Q : {Q : HeightOneSpectrum (𝓞 L) //
          Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal} //
        IsArithFrobAt (𝓞 K) sigma Q.val.asIdeal} ≃
        {Q : p.asIdeal.primesOver (𝓞 L) // IsArithFrobAt (𝓞 K) sigma Q.val} :=
    (HeightOneSpectrum.equivPrimesOver (𝓞 L) p.ne_bot).subtypeEquiv fun _ ↦ Iff.rfl
  let codomainEquiv :
      {Q : p.asIdeal.primesOver (𝓞 L) // IsArithFrobAt (𝓞 K) sigma Q.val} ≃
        {Q : Ideal (𝓞 L) // ∃ (_ : Q.IsPrime) (_ : Q.LiesOver p.asIdeal) (_ : Q ≠ ⊥),
          IsArithFrobAt (𝓞 K) sigma Q} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun Q : Ideal (𝓞 L) ↦ Q ∈ p.asIdeal.primesOver (𝓞 L))
      (fun Q ↦ IsArithFrobAt (𝓞 K) sigma Q)).trans
      (Equiv.subtypeEquivRight fun Q ↦ by
        constructor
        · rintro ⟨hQ, hfrob⟩
          exact ⟨hQ.1, hQ.2, Ideal.ne_bot_of_mem_primesOver p.ne_bot hQ, hfrob⟩
        · rintro ⟨hprime, hover, -, hfrob⟩
          exact ⟨⟨hprime, hover⟩, hfrob⟩)
  exact domainEquiv.trans (coreEquiv.trans codomainEquiv)




end IsDedekindDomain.HeightOneSpectrum
