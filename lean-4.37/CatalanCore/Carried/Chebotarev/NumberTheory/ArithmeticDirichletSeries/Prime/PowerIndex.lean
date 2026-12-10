/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Counting

set_option autoImplicit true

public section

open scoped nonZeroDivisors NumberField
open IsDedekindDomain NumberField TauCeti

variable {K : Type*} [Field K] [NumberField K]

namespace IsDedekindDomain.HeightOneSpectrum

/-- The prime-power ideal `𝔭 ^ (k + 1)`. -/
def idealPrimePowerOf (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) : IdealPrimePower K :=
  ⟨⟨P.asIdeal ^ (k + 1), pow_mem (mem_nonZeroDivisors_of_ne_zero P.ne_bot) _⟩,
    ⟨P.asIdeal, k + 1, Ideal.prime_of_isPrime P.ne_bot P.isPrime, k.succ_pos, rfl⟩⟩

@[simp]
theorem coe_idealPrimePowerOf (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    ((P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = P.asIdeal ^ (k + 1) :=
  (rfl)


@[simp]
theorem primePowerBase_idealPrimePowerOf (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    primePowerBase (P.idealPrimePowerOf k) = P :=
  HeightOneSpectrum.ext
    (primePowerBase_asIdeal_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime)
      (P.coe_idealPrimePowerOf k).symm)

@[simp]
theorem primePowerExponent_idealPrimePowerOf (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    primePowerExponent (P.idealPrimePowerOf k) = k + 1 :=
  primePowerExponent_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime)
    (P.coe_idealPrimePowerOf k).symm

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- **A prime-power ideal is a prime and an exponent.** The bijection `(𝔭, k) ↦ 𝔭 ^ (k + 1)` from
height-one primes and natural numbers onto the prime-power ideals of `𝓞 K`.

This is the ideal analogue of `Nat.Primes.prodNatEquiv`. -/
noncomputable def idealPrimePowerEquiv :
    HeightOneSpectrum (𝓞 K) × ℕ ≃ IdealPrimePower K where
  toFun Pk := Pk.1.idealPrimePowerOf Pk.2
  invFun A := (primePowerBase A, primePowerExponent A - 1)
  left_inv := by
    rintro ⟨P, k⟩
    simp
  right_inv A := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [HeightOneSpectrum.coe_idealPrimePowerOf, Nat.sub_add_cancel (primePowerExponent_pos A)]
    exact primePowerBase_pow_primePowerExponent A

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

@[simp]
theorem idealPrimePowerEquiv_apply (P : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    idealPrimePowerEquiv (P, k) = P.idealPrimePowerOf k :=
  (rfl)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti


variable {α : Type*} [AddCommGroup α] [UniformSpace α] [IsUniformAddGroup α] [CompleteSpace α]
  {f : (Ideal (𝓞 K))⁰ → α}


section Norm

variable {β : Type*} [NormedAddCommGroup β] {g : (Ideal (𝓞 K))⁰ → β}


end Norm

variable [T0Space α]

/-- **Summing over prime-power ideals is summing over primes and exponents.**  Stated for an
arbitrary family on the prime-power ideals, not only for one restricted from the nonzero
ideals. -/
theorem tsum_idealPrimePower_eq {g : IdealPrimePower K → α} (hg : Summable g) :
    ∑' (P : HeightOneSpectrum (𝓞 K)) (k : ℕ), g (P.idealPrimePowerOf k)
      = ∑' A : IdealPrimePower K, g A := calc
  _ = ∑' Pk : HeightOneSpectrum (𝓞 K) × ℕ, g (idealPrimePowerEquiv Pk) := by
    simpa using (hg.comp_injective idealPrimePowerEquiv.injective).tsum_prod.symm
  _ = _ := by rw [← Equiv.tsum_eq idealPrimePowerEquiv]

/-- **A sum supported on prime powers is a sum over primes and exponents.** -/
theorem tsum_eq_tsum_idealPrimePower_of_support_subset (hfm : Summable f)
    (hf : Function.support f ⊆ {A : (Ideal (𝓞 K))⁰ | IsPrimePow (A : Ideal (𝓞 K))}) :
    ∑' A : (Ideal (𝓞 K))⁰, f A
      = ∑' (P : HeightOneSpectrum (𝓞 K)) (k : ℕ),
          f (P.idealPrimePowerOf k : (Ideal (𝓞 K))⁰) := by
  rw [tsum_idealPrimePower_eq (g := fun A : IdealPrimePower K ↦ f A.val) (hfm.subtype _)]
  exact (tsum_subtype_eq_of_support_subset hf).symm

end TauCeti
