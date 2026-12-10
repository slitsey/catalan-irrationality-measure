/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import CatalanCore.Carried.Chebotarev.RingTheory.ClassGroup.Basic
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Away

set_option autoImplicit true

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors

namespace TauCeti.NumberFieldArithmetic

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A principal fractional ideal is away from `S` exactly when its generator is an `Sᶜ`-unit,
that is, a local unit at every prime of `S`. -/
@[simp↓]
theorem toPrincipalIdeal_mem_idealsAway_iff {S : Finset (HeightOneSpectrum R)} {x : Kˣ} :
    toPrincipalIdeal R K x ∈ idealsAway K S ↔ x ∈ (S : Set (HeightOneSpectrum R))ᶜ.unit K := by
  rw [mem_idealsAway_iff]
  -- Mathlib has no S-unit membership lemma; unfold the defining valuation condition.
  change _ ↔ ∀ v ∉ (S : Set (HeightOneSpectrum R))ᶜ, v.valuation K (x : K) = 1
  simp only [Set.mem_compl_iff, Finset.mem_coe, not_not]
  refine forall_congr' fun v ↦ forall_congr' fun _ ↦ ?_
  rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation, neg_eq_zero]
  constructor
  · intro h
    have hne : v.valuation K (x : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
    rw [← WithZero.exp_log hne, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

variable (K) in
/-- The principal-ideal map on `Sᶜ`-units, taking values in the fractional ideals away from `S`.
The domain records the local-unit condition at every prime of `S`. -/
noncomputable def principalIdealAway (S : Finset (HeightOneSpectrum R)) :
    (S : Set (HeightOneSpectrum R))ᶜ.unit K →* idealsAway K S :=
  ((toPrincipalIdeal R K).comp ((S : Set (HeightOneSpectrum R))ᶜ.unit K).subtype).codRestrict _
    fun x ↦ toPrincipalIdeal_mem_idealsAway_iff.mpr x.property

/-- The restricted principal-ideal map does not change the underlying principal ideal. -/
@[simp]
theorem coe_principalIdealAway (S : Finset (HeightOneSpectrum R))
    (x : (S : Set (HeightOneSpectrum R))ᶜ.unit K) :
    (principalIdealAway K S x : (FractionalIdeal R⁰ K)ˣ) = toPrincipalIdeal R K (x : Kˣ) :=
  (rfl)


/-- The principal ideals away from `S` are exactly the kernel of the ordinary class map. -/
theorem range_principalIdealAway (S : Finset (HeightOneSpectrum R)) :
    (principalIdealAway K S).range =
      ((ClassGroup.mk K).comp (idealsAway K S).subtype).ker := by
  ext I
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.comp_apply,
    Subgroup.subtype_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, coe_principalIdealAway S x⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, toPrincipalIdeal_mem_idealsAway_iff.mp (hx ▸ I.property)⟩, ?_⟩
    exact Subtype.ext ((coe_principalIdealAway S _).trans hx)

end TauCeti.NumberFieldArithmetic

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]


end Ideal
