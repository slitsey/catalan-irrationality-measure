/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.PowerFactor

set_option autoImplicit true

public section

open scoped nonZeroDivisors NumberField
open IsDedekindDomain (HeightOneSpectrum)

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K]

/-- The absolute norm is multiplicative on prime powers. -/
theorem absNorm_primeIdealPow [IsDedekindDomain (𝓞 K)] (P : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    Ideal.absNorm (primeIdealPow P e : Ideal (𝓞 K)) = Ideal.absNorm P.asIdeal ^ e := by
  rw [coe_primeIdealPow, map_pow]

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

namespace IdealArithmeticFunction

variable {K : Type*} [Field K]

/-- The canonical local power series of `f` at a height-one prime `P`; its coefficient at `n` is
the value of `f` at the nonzero ideal `P ^ n`. -/
noncomputable def localPowerSeries (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ f (P.primeIdealPow n)

/-- Coefficients of the canonical local power series are the prime-power values of `f`. -/
@[simp]
theorem coeff_localPowerSeries (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    PowerSeries.coeff n (localPowerSeries f P) =
      f (P.primeIdealPow n) := by
  simp only [localPowerSeries, PowerSeries.coeff_mk]



/-- The canonical local arithmetic factor at `P`, obtained by substituting `N(P)⁻ˢ` into the
formal prime-power series through Mathlib's `ArithmeticFunction.ofPowerSeries`. -/
noncomputable def localArithmeticFactor [IsDedekindDomain (𝓞 K)] (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℂ :=
  ArithmeticFunction.ofPowerSeries (Ideal.absNorm P.asIdeal) (localPowerSeries f P)


section NumberField

variable [NumberField K]

/-- At a power of `N(P)`, the local arithmetic factor is the corresponding value at `P ^ n`. -/
@[simp]
theorem localArithmeticFactor_apply_pow (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    localArithmeticFactor f P (Ideal.absNorm P.asIdeal ^ n) =
      f (P.primeIdealPow n) := by
  rw [localArithmeticFactor, ArithmeticFunction.ofPowerSeries_apply_pow
    (NumberField.HeightOneSpectrum.one_lt_absNorm P)]
  exact coeff_localPowerSeries f P n

/-- A local arithmetic factor vanishes away from powers of its prime-ideal norm. -/
@[simp]
theorem localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) {m : ℕ}
    (hm : ¬ ∃ n : ℕ, Ideal.absNorm P.asIdeal ^ n = m) :
    localArithmeticFactor f P m = 0 := by
  rw [localArithmeticFactor, ArithmeticFunction.ofPowerSeries_apply
    (NumberField.HeightOneSpectrum.one_lt_absNorm P),
    Function.extend_apply' _ _ _ (by simpa using hm), Pi.zero_apply]






end NumberField


section IsDedekindDomain

variable [IsDedekindDomain (𝓞 K)]


end IsDedekindDomain

/-! ### Finite Euler products -/

/-- The part of `f` supported on the nonzero ideals all of whose prime factors lie in `S`: it
agrees with `f` there and vanishes on every other nonzero ideal. Being supported on `S` is
`Ideal.IsPrimeTo · Sᶜ`, that no prime outside `S` divides the ideal. Use
`supportedPart_apply_of_isPrimeTo_compl` and `supportedPart_apply_of_not_isPrimeTo_compl` rather
than unfolding. -/
noncomputable def supportedPart (f : IdealArithmeticFunction K)
    (S : Set (HeightOneSpectrum (𝓞 K))) : IdealArithmeticFunction K :=
  Set.indicator {A : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ} f

variable {f : IdealArithmeticFunction K} {S : Set (HeightOneSpectrum (𝓞 K))}
  {A : (Ideal (𝓞 K))⁰}

/-- On an ideal supported on `S`, the restriction of `f` to `S` is `f`. -/
@[simp]
theorem supportedPart_apply_of_isPrimeTo_compl (hA : Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ) :
    supportedPart f S A = f A :=
  Set.indicator_of_mem
    (s := {A : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ}) hA f

/-- On an ideal with a prime factor outside `S`, the restriction of `f` to `S` vanishes. -/
@[simp]
theorem supportedPart_apply_of_not_isPrimeTo_compl (hA : ¬ Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ) :
    supportedPart f S A = 0 :=
  Set.indicator_of_notMem
    (s := {A : (Ideal (𝓞 K))⁰ | Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ}) hA f

/-- The restriction of `f` to `S` is supported on the ideals supported on `S`. -/
theorem isPrimeTo_compl_of_supportedPart_apply_ne_zero (hA : supportedPart f S A ≠ 0) :
    Ideal.IsPrimeTo (A : Ideal (𝓞 K)) Sᶜ :=
  not_not.mp fun h ↦ hA (supportedPart_apply_of_not_isPrimeTo_compl h)


section IsDedekindDomain

variable [IsDedekindDomain (𝓞 K)]

/-- The unit ideal is supported on every set of primes. This is not marked `@[simp]`: `simp`
already reaches it through `supportedPart_apply_of_isPrimeTo_compl`. -/
theorem supportedPart_one (f : IdealArithmeticFunction K) (S : Set (HeightOneSpectrum (𝓞 K))) :
    supportedPart f S 1 = f 1 :=
  supportedPart_apply_of_isPrimeTo_compl (by simp [Ideal.one_eq_top])

/-- Restricting a multiplicative ideal arithmetic function to the ideals supported on `S` keeps it
multiplicative: an ideal is supported on `S` exactly when both factors of a product are. -/
theorem IsMultiplicative.supportedPart (hf : f.IsMultiplicative)
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    (IdealArithmeticFunction.supportedPart f S).IsMultiplicative := by
  refine ⟨by rw [supportedPart_one, hf.map_one], fun {I J} hIJ ↦ ?_⟩
  by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) Sᶜ
  · by_cases hJ : Ideal.IsPrimeTo (J : Ideal (𝓞 K)) Sᶜ
    · rw [supportedPart_apply_of_isPrimeTo_compl (A := I * J)
        (by rw [Submonoid.coe_mul]; exact Ideal.isPrimeTo_mul_iff.mpr ⟨hI, hJ⟩),
        supportedPart_apply_of_isPrimeTo_compl hI, supportedPart_apply_of_isPrimeTo_compl hJ,
        hf.map_mul_of_isRelPrime hIJ]
    · rw [supportedPart_apply_of_not_isPrimeTo_compl (A := I * J)
        (by rw [Submonoid.coe_mul, Ideal.isPrimeTo_mul_iff]; tauto),
        supportedPart_apply_of_not_isPrimeTo_compl hJ, mul_zero]
  · rw [supportedPart_apply_of_not_isPrimeTo_compl (A := I * J)
      (by rw [Submonoid.coe_mul, Ideal.isPrimeTo_mul_iff]; tauto),
      supportedPart_apply_of_not_isPrimeTo_compl hI, zero_mul]

/-- Only the unit ideal is supported on no prime at all, so the empty restriction is the
convolution identity scaled by the value at the unit ideal. -/
@[simp]
theorem supportedPart_empty (f : IdealArithmeticFunction K) :
    supportedPart f ∅ = f 1 • delta := by
  funext A
  have hiff : Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (∅ : Set (HeightOneSpectrum (𝓞 K)))ᶜ ↔ A = 1 := by
    rw [Set.compl_empty, Ideal.isPrimeTo_univ_iff, ← Ideal.one_eq_top]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rcases eq_or_ne A 1 with rfl | hA
  · simp
  · simp [supportedPart_apply_of_not_isPrimeTo_compl fun h ↦ hA (hiff.mp h),
      delta_of_ne_one hA]

/-- **A surviving `{P}`-part is a power of `P`.**  The restriction to the powers of a single prime
kills every ideal not prime to `{P}ᶜ`, and for a single prime that condition is exactly being a
power of `P`. -/
private theorem exists_eq_pow_of_supportedPart_singleton_apply_ne_zero
    {P : HeightOneSpectrum (𝓞 K)} {I : (Ideal (𝓞 K))⁰} (hI : supportedPart f {P} I ≠ 0) :
    ∃ m : ℕ, (I : Ideal (𝓞 K)) = P.asIdeal ^ m :=
  Ideal.isPrimeTo_compl_singleton_iff.mp (isPrimeTo_compl_of_supportedPart_apply_ne_zero hI)

end IsDedekindDomain

variable [NumberField K]

/-- **Only the `S`-part/`P`-part pair survives.**  Where `A` is `P ^ n` times an ideal `B` prime to
`Sᶜ`, and `C` is that power of `P`, every pair of the antidiagonal of `A` other than `(B, C)`
contributes zero to the convolution. -/
private theorem supportedPart_mul_eq_zero_of_ne {P : HeightOneSpectrum (𝓞 K)} (hPS : P ∈ Sᶜ)
    {A B C : (Ideal (𝓞 K))⁰} {n : ℕ} (hB : Ideal.IsPrimeTo (B : Ideal (𝓞 K)) Sᶜ)
    (hC : (C : Ideal (𝓞 K)) = P.asIdeal ^ n)
    (hA : (A : Ideal (𝓞 K)) = P.asIdeal ^ n * (B : Ideal (𝓞 K))) :
    ∀ p ∈ Ideal.divisorsAntidiagonal A, p ≠ (B, C) →
      supportedPart f S p.1 * supportedPart f {P} p.2 = 0 := by
  intro p hp hne
  by_contra hp0
  have h1 := isPrimeTo_compl_of_supportedPart_apply_ne_zero (left_ne_zero_of_mul hp0)
  obtain ⟨m, h2⟩ :=
    exists_eq_pow_of_supportedPart_singleton_apply_ne_zero (right_ne_zero_of_mul hp0)
  have hmul : (p.1 : Ideal (𝓞 K)) * (p.2 : Ideal (𝓞 K)) = (A : Ideal (𝓞 K)) := by
    rw [← Submonoid.coe_mul, Ideal.mem_divisorsAntidiagonal.mp hp]
  have heq : P.asIdeal ^ m * (p.1 : Ideal (𝓞 K)) = P.asIdeal ^ n * (B : Ideal (𝓞 K)) := by
    rw [← h2, mul_comm, hmul, hA]
  obtain ⟨rfl, hval⟩ :=
    Ideal.eq_and_eq_of_pow_mul_eq_pow_mul P.ne_bot (h1.not_dvd hPS) (hB.not_dvd hPS) heq
  exact hne (Prod.ext (Subtype.ext hval) (Subtype.ext (h2.trans hC.symm)))

/-- **A nonvanishing summand forces the support.**  If any pair in the antidiagonal of `A`
contributes to the convolution, then `A` itself is prime to `(insert P S)ᶜ`: its left factor is
prime to `Sᶜ` and its right factor is a power of `P`. -/
private theorem isPrimeTo_compl_insert_of_supportedPart_mul_ne_zero
    {P : HeightOneSpectrum (𝓞 K)} {A : (Ideal (𝓞 K))⁰} {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰}
    (hp : p ∈ Ideal.divisorsAntidiagonal A)
    (hp0 : supportedPart f S p.1 * supportedPart f {P} p.2 ≠ 0) :
    Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (insert P S)ᶜ := by
  have h1 := isPrimeTo_compl_of_supportedPart_apply_ne_zero (left_ne_zero_of_mul hp0)
  obtain ⟨m, h2⟩ :=
    exists_eq_pow_of_supportedPart_singleton_apply_ne_zero (right_ne_zero_of_mul hp0)
  rw [← congrArg Subtype.val (Ideal.mem_divisorsAntidiagonal.mp hp), Submonoid.coe_mul]
  refine Ideal.isPrimeTo_mul_iff.mpr
    ⟨h1.mono (Set.compl_subset_compl.mpr (Set.subset_insert P S)), ?_⟩
  rw [h2]
  exact (Ideal.isPrimeTo_asIdeal_iff.mpr (by simp)).pow m

/-- **Splitting off one prime.** For a multiplicative `f`, adjoining a prime `P ∉ S` to the support
convolves the restriction to `S` with the restriction to the powers of `P`; the factorization of an
ideal supported on `insert P S` into its `P`-part and its `S`-part is unique, so exactly one
summand of the convolution survives. -/
theorem supportedPart_insert (hf : f.IsMultiplicative) {P : HeightOneSpectrum (𝓞 K)}
    (hP : P ∉ S) :
    supportedPart f (insert P S) = convolution (supportedPart f S) (supportedPart f {P}) := by
  have hPS : P ∈ Sᶜ := Set.mem_compl hP
  funext A
  rw [convolution_apply]
  by_cases hA : Ideal.IsPrimeTo (A : Ideal (𝓞 K)) (insert P S)ᶜ
  · obtain ⟨n, J, hJ, hAJ⟩ := hA.exists_eq_pow_mul (𝔭 := P)
    obtain ⟨B, rfl⟩ : ∃ B : (Ideal (𝓞 K))⁰, (B : Ideal (𝓞 K)) = J :=
      ⟨⟨J, mem_nonZeroDivisors_of_ne_zero (by simpa using hJ.ne_bot)⟩, rfl⟩
    have hCP : Ideal.IsPrimeTo ((P.primeIdealPow n : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
        ({P} : Set (HeightOneSpectrum (𝓞 K)))ᶜ :=
      Ideal.isPrimeTo_compl_singleton_iff.mpr ⟨n, P.coe_primeIdealPow n⟩
    have hBC : B * P.primeIdealPow n = A :=
      Subtype.ext (by rw [Submonoid.coe_mul, P.coe_primeIdealPow, mul_comm, ← hAJ])
    rw [Finset.sum_eq_single_of_mem (B, P.primeIdealPow n)
        (Ideal.mem_divisorsAntidiagonal.mpr hBC)
        (supportedPart_mul_eq_zero_of_ne hPS hJ (P.coe_primeIdealPow n) hAJ),
      supportedPart_apply_of_isPrimeTo_compl hA, supportedPart_apply_of_isPrimeTo_compl hJ,
      supportedPart_apply_of_isPrimeTo_compl hCP,
      ← hf.map_mul_of_isRelPrime
        ((hJ.mono (Set.singleton_subset_iff.mpr hPS)).isRelPrime hCP), hBC]
  · rw [supportedPart_apply_of_not_isPrimeTo_compl hA]
    exact (Finset.sum_eq_zero fun p hp ↦ not_not.mp fun hp0 ↦
      hA (isPrimeTo_compl_insert_of_supportedPart_mul_ne_zero hp hp0)).symm

/-- The norm coefficients of the restriction to the powers of a single prime `P` are exactly its
canonical local arithmetic factor. -/
@[simp]
theorem normCoeff_supportedPart_singleton (f : IdealArithmeticFunction K)
    (P : HeightOneSpectrum (𝓞 K)) :
    normCoeff K (supportedPart f {P}) = localArithmeticFactor f P := by
  have h2 : 2 ≤ Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
  ext n
  rw [normCoeff_eq_sum_normFiber]
  by_cases hn : ∃ k : ℕ, Ideal.absNorm P.asIdeal ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    have hCmem : P.primeIdealPow k ∈ normFiber K (Ideal.absNorm P.asIdeal ^ k) := by
      rw [mem_normFiber, P.coe_primeIdealPow, map_pow]
    have hother : ∀ I ∈ normFiber K (Ideal.absNorm P.asIdeal ^ k), I ≠ P.primeIdealPow k →
        supportedPart f ({P} : Set (HeightOneSpectrum (𝓞 K))) I = 0 := by
      intro I hI hIC
      by_contra hI0
      obtain ⟨j, hj⟩ := exists_eq_pow_of_supportedPart_singleton_apply_ne_zero hI0
      have hjk : Ideal.absNorm P.asIdeal ^ j = Ideal.absNorm P.asIdeal ^ k := by
        rw [← map_pow, ← hj]
        exact (mem_normFiber K).mp hI
      exact hIC (Subtype.ext (by rw [hj, P.coe_primeIdealPow, Nat.pow_right_injective h2 hjk]))
    rw [Finset.sum_eq_single_of_mem (P.primeIdealPow k) hCmem hother,
      supportedPart_apply_of_isPrimeTo_compl
        (Ideal.isPrimeTo_compl_singleton_iff.mpr ⟨k, P.coe_primeIdealPow k⟩),
      localArithmeticFactor_apply_pow]
  · rw [localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq f P hn]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    by_contra hI0
    obtain ⟨j, hj⟩ := exists_eq_pow_of_supportedPart_singleton_apply_ne_zero hI0
    exact hn ⟨j, by rw [← map_pow, ← hj]; exact (mem_normFiber K).mp hI⟩









end IdealArithmeticFunction

end TauCeti
