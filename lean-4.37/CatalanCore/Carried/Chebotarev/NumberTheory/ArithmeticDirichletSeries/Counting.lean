/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Weight
public import CatalanCore.Carried.Chebotarev.Order.Northcott.Basic
public import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import Mathlib.Order.Filter.AtTopBot.Finset
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.FinitePlace.Basic

set_option autoImplicit true

public section

namespace TauCeti

open Filter
open scoped nonZeroDivisors NumberField
open IsDedekindDomain

/-! ### Ideals and height-one primes of bounded absolute norm -/

variable (K : Type*) [Field K] [NumberField K]

/-- The nonzero integral ideals of `𝓞 K` of absolute norm at most `x`. -/
noncomputable abbrev idealsLE (x : ℝ) : Finset ((Ideal (𝓞 K))⁰) :=
  normLE (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) x

/-- The height-one primes of `𝓞 K` of absolute norm at most `x`. -/
noncomputable abbrev primesLE (x : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  normLE (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) x

/-- A nonzero integral ideal which is a positive power of a prime ideal. -/
abbrev IdealPrimePower :=
  {A : (Ideal (𝓞 K))⁰ // IsPrimePow (A : Ideal (𝓞 K))}

/-- Absolute norm is Northcott on prime-power ideals, by restriction from nonzero ideals. -/
instance instNorthcottAbsNormIdealPrimePower :
    Northcott (fun A : IdealPrimePower K ↦ Ideal.absNorm (A : Ideal (𝓞 K))) :=
  ⟨fun B ↦ (Northcott.finite_le
    (h := fun A : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (A : Ideal (𝓞 K))) B).preimage
      fun _ _ _ _ h ↦ Subtype.ext h⟩

/-- The prime-power ideals of `𝓞 K` of absolute norm at most `x`. -/
noncomputable abbrev primePowersLE (x : ℝ) : Finset (IdealPrimePower K) :=
  normLE (fun A : IdealPrimePower K ↦ Ideal.absNorm (A : Ideal (𝓞 K))) x


variable {K}

/-- The absolute norm of a nonzero integral ideal is at least `1`, as a real number. -/
theorem one_le_absNorm_real_of_nonZeroDivisors (I : (Ideal (𝓞 K))⁰) :
    (1 : ℝ) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) := by
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

/-- The absolute norm of a height-one prime is at least `2`, as a real number. -/
theorem two_le_absNorm_asIdeal_real (v : HeightOneSpectrum (𝓞 K)) :
    (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v


/-- The **exponent** of a prime-power ideal `A`: the unique `k ≥ 1` with `A = 𝔭 ^ k`. -/
noncomputable def primePowerExponent (A : IdealPrimePower K) : ℕ :=
  A.property.choose_spec.choose

/-- The **prime base** of a prime-power ideal `A`: the unique height-one prime `𝔭` with
`A = 𝔭 ^ k` for some `k ≥ 1`. -/
noncomputable def primePowerBase (A : IdealPrimePower K) : HeightOneSpectrum (𝓞 K) where
  asIdeal := A.property.choose
  isPrime := Ideal.isPrime_of_prime A.property.choose_spec.choose_spec.1
  ne_bot := A.property.choose_spec.choose_spec.1.ne_zero

/-- The ideal underlying the prime base of a prime-power ideal is prime. -/
theorem prime_primePowerBase (A : IdealPrimePower K) : Prime (primePowerBase A).asIdeal :=
  A.property.choose_spec.choose_spec.1

omit [NumberField K] in
/-- The exponent of a prime-power ideal is positive. -/
theorem primePowerExponent_pos (A : IdealPrimePower K) : 0 < primePowerExponent A :=
  A.property.choose_spec.choose_spec.2.1

/-- The defining factorization of a prime-power ideal. -/
theorem primePowerBase_pow_primePowerExponent (A : IdealPrimePower K) :
    (primePowerBase A).asIdeal ^ primePowerExponent A = (A : Ideal (𝓞 K)) :=
  A.property.choose_spec.choose_spec.2.2

/-- The prime base is determined by any factorization of `A` as a power of a prime. -/
theorem primePowerBase_asIdeal_eq {A : IdealPrimePower K} {P : Ideal (𝓞 K)} (hP : Prime P)
    {k : ℕ} (hpow : P ^ k = (A : Ideal (𝓞 K))) :
    (primePowerBase A).asIdeal = P :=
  eq_of_prime_pow_eq (prime_primePowerBase A) hP (primePowerExponent_pos A)
    ((primePowerBase_pow_primePowerExponent A).trans hpow.symm)


/-- The absolute norm of a prime-power ideal is the corresponding power of the norm of its
prime base. -/
theorem absNorm_eq_absNorm_primePowerBase_pow (A : IdealPrimePower K) :
    Ideal.absNorm (A : Ideal (𝓞 K)) =
      Ideal.absNorm (primePowerBase A).asIdeal ^ primePowerExponent A := by
  rw [← primePowerBase_pow_primePowerExponent A, map_pow]

/-- **Membership in the prime-power cutoff, read off the base and the exponent.** The cutoff
bounds a prime power's own absolute norm, and that norm is `N(𝔭) ^ k`, so membership is exactly
the bound the counting arguments use. Both steps are equivalences, so this is an `iff`.

Deliberately not `@[simp]`: `mem_normLE` already carries `@[simp, grind =]` on the same
reducible head and would compete with it. -/
theorem mem_primePowersLE_iff {x : ℝ} {A : IdealPrimePower K} :
    A ∈ primePowersLE K x ↔
      ((Ideal.absNorm (primePowerBase A).asIdeal : ℝ)) ^ primePowerExponent A ≤ x := by
  rw [mem_normLE, absNorm_eq_absNorm_primePowerBase_pow, Nat.cast_pow]

/-- The absolute norm of a prime-power ideal is a prime power: `N(𝔭 ^ k) = p ^ (f k)` for the
rational prime `p` below `𝔭` and the residue degree `f`. -/
theorem isPrimePow_absNorm (A : IdealPrimePower K) :
    IsPrimePow (Ideal.absNorm (A : Ideal (𝓞 K))) := by
  have : ((primePowerBase A).asIdeal).IsMaximal :=
    Ideal.IsPrime.isMaximal (primePowerBase A).isPrime (primePowerBase A).ne_bot
  obtain ⟨p, m, hm, -, hp, hnorm⟩ :=
    Ideal.exists_prime_and_absNorm_eq_pow (primePowerBase A).asIdeal
  refine ⟨p, m * primePowerExponent A, hp.prime, Nat.mul_pos hm (primePowerExponent_pos A), ?_⟩
  rw [pow_mul, ← hnorm, ← absNorm_eq_absNorm_primePowerBase_pow]

/-- The exponent is determined by any factorization of `A` as a power of a prime. -/
theorem primePowerExponent_eq {A : IdealPrimePower K} {P : Ideal (𝓞 K)} (hP : Prime P)
    {k : ℕ} (hpow : P ^ k = (A : Ideal (𝓞 K))) :
    primePowerExponent A = k := by
  have hbase : (primePowerBase A).asIdeal = P := primePowerBase_asIdeal_eq hP hpow
  have hnorm : Ideal.absNorm P ^ primePowerExponent A = Ideal.absNorm P ^ k := by
    rw [← map_pow, ← map_pow, hpow, ← hbase, primePowerBase_pow_primePowerExponent A]
  refine Nat.pow_right_injective ?_ hnorm
  have h2 : (2 : ℝ) ≤ Ideal.absNorm (primePowerBase A).asIdeal :=
    two_le_absNorm_asIdeal_real _
  rw [hbase] at h2
  exact_mod_cast h2

/-- A prime-power ideal is determined by its prime base and its exponent. -/
theorem idealPrimePower_eq_of_base_eq_of_exponent_eq {A B : IdealPrimePower K}
    (hbase : primePowerBase A = primePowerBase B)
    (hexp : primePowerExponent A = primePowerExponent B) : A = B := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [← primePowerBase_pow_primePowerExponent A, ← primePowerBase_pow_primePowerExponent B,
    hbase, hexp]

/-- A prime-power ideal has exponent one exactly when it is itself prime. -/
@[simp] theorem primePowerExponent_eq_one_iff (A : IdealPrimePower K) :
    primePowerExponent A = 1 ↔ Prime (A : Ideal (𝓞 K)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ primePowerExponent_eq h (pow_one _)⟩
  rw [← primePowerBase_pow_primePowerExponent A, h, pow_one]
  exact prime_primePowerBase A

/-- A prime-power ideal which is not prime has exponent at least two. -/
theorem two_le_primePowerExponent {A : IdealPrimePower K} (hA : ¬ Prime (A : Ideal (𝓞 K))) :
    2 ≤ primePowerExponent A := by
  have h₁ := primePowerExponent_pos A
  have h₂ : primePowerExponent A ≠ 1 := fun h ↦ hA ((primePowerExponent_eq_one_iff A).mp h)
  omega

/-- A height-one prime, seen as the prime-power ideal of exponent one that it is. -/
def IdealPrimePower.ofPrime (v : HeightOneSpectrum (𝓞 K)) : IdealPrimePower K :=
  ⟨⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩,
    v.asIdeal, 1, Ideal.prime_of_isPrime v.ne_bot v.isPrime, one_pos, pow_one _⟩

/-- The ideal underlying `TauCeti.IdealPrimePower.ofPrime v` is the prime ideal of `v`. -/
@[simp]
theorem IdealPrimePower.coe_ofPrime (v : HeightOneSpectrum (𝓞 K)) :
    (IdealPrimePower.ofPrime v : Ideal (𝓞 K)) = v.asIdeal :=
  (rfl)

/-- The underlying ideal of a height-one prime is prime. -/
theorem IdealPrimePower.prime_ofPrime (v : HeightOneSpectrum (𝓞 K)) :
    Prime ((IdealPrimePower.ofPrime v : IdealPrimePower K) : Ideal (𝓞 K)) :=
  Ideal.prime_of_isPrime v.ne_bot v.isPrime

/-- A height-one prime is its own prime base. -/
@[simp]
theorem primePowerBase_ofPrime (v : HeightOneSpectrum (𝓞 K)) :
    primePowerBase (IdealPrimePower.ofPrime v) = v :=
  HeightOneSpectrum.ext
    (primePowerBase_asIdeal_eq (IdealPrimePower.prime_ofPrime v) (pow_one _))

/-- A height-one prime has exponent one as a prime-power ideal. -/
@[simp]
theorem primePowerExponent_ofPrime (v : HeightOneSpectrum (𝓞 K)) :
    primePowerExponent (IdealPrimePower.ofPrime v) = 1 :=
  primePowerExponent_eq (IdealPrimePower.prime_ofPrime v) (pow_one _)

/-- A prime prime-power ideal is its own prime base, seen as a prime-power ideal. -/
@[simp]
theorem IdealPrimePower.ofPrime_primePowerBase {A : IdealPrimePower K}
    (hA : Prime (A : Ideal (𝓞 K))) : IdealPrimePower.ofPrime (primePowerBase A) = A := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [IdealPrimePower.coe_ofPrime, ← primePowerBase_pow_primePowerExponent A,
    (primePowerExponent_eq_one_iff A).mpr hA, pow_one]

/-- Below a cutoff, the prime-power ideals which are themselves prime are exactly the images
under `TauCeti.IdealPrimePower.ofPrime` of the height-one primes below that cutoff. -/
private theorem primePowersLE_filter_prime (x : ℝ)
    [DecidablePred fun A : IdealPrimePower K ↦ Prime (A : Ideal (𝓞 K))] :
    (primePowersLE K x).filter (fun A : IdealPrimePower K ↦ Prime (A : Ideal (𝓞 K)))
      = (primesLE K x).image IdealPrimePower.ofPrime := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_image, mem_normLE]
  refine ⟨fun ⟨hle, hA⟩ ↦ ⟨primePowerBase A, ?_, IdealPrimePower.ofPrime_primePowerBase hA⟩,
    fun ⟨v, hv, hvA⟩ ↦ ?_⟩
  · have hbase : ((IdealPrimePower.ofPrime (primePowerBase A) : IdealPrimePower K) :
        Ideal (𝓞 K)) = (A : Ideal (𝓞 K)) :=
      congrArg (fun B : IdealPrimePower K ↦ (B : Ideal (𝓞 K)))
        (IdealPrimePower.ofPrime_primePowerBase hA)
    rw [IdealPrimePower.coe_ofPrime] at hbase
    rw [hbase]
    exact hle
  · subst hvA
    exact ⟨hv, IdealPrimePower.prime_ofPrime v⟩









variable (K)

/-! ### Summatory functions over ideals and over primes -/

/-- The inclusive summatory function of a weight on the nonzero integral ideals of `𝓞 K`. -/
noncomputable abbrev idealSummatory {M : Type*} [AddCommMonoid M]
    (w : (Ideal (𝓞 K))⁰ → M) (x : ℝ) : M :=
  summatory (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K))) w x

/-- The inclusive summatory function of a weight on the height-one primes of `𝓞 K`. -/
noncomputable abbrev primeSummatory {M : Type*} [AddCommMonoid M]
    (w : HeightOneSpectrum (𝓞 K) → M) (x : ℝ) : M :=
  summatory (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) w x

/-- The inclusive summatory function of a weight on prime-power ideals of `𝓞 K`. -/
noncomputable abbrev primePowerSummatory {M : Type*} [AddCommMonoid M]
    (w : IdealPrimePower K → M) (x : ℝ) : M :=
  summatory (fun A : IdealPrimePower K ↦ Ideal.absNorm (A : Ideal (𝓞 K))) w x

/-- An ideal summatory function is the sum of its weight over the inclusive cutoff carrier. -/
theorem idealSummatory_apply {M : Type*} [AddCommMonoid M] (w : (Ideal (𝓞 K))⁰ → M) (x : ℝ) :
    idealSummatory K w x = ∑ I ∈ idealsLE K x, w I :=
  summatory_apply _ w x

/-- A prime summatory function is the sum of its weight over the inclusive cutoff carrier. -/
theorem primeSummatory_apply {M : Type*} [AddCommMonoid M]
    (w : HeightOneSpectrum (𝓞 K) → M) (x : ℝ) :
    primeSummatory K w x = ∑ v ∈ primesLE K x, w v :=
  summatory_apply _ w x

/-- A prime-power summatory function is the sum of its weight over the inclusive cutoff carrier. -/
theorem primePowerSummatory_apply {M : Type*} [AddCommMonoid M]
    (w : IdealPrimePower K → M) (x : ℝ) :
    primePowerSummatory K w x = ∑ A ∈ primePowersLE K x, w A :=
  summatory_apply _ w x

/-- A prime-power weight vanishing off the primes themselves has the same summatory function as
its restriction to the primes.  This is what separates the exponent-one part of a sum over prime
powers, such as Chebyshev's `ϑ` inside `ψ`. -/
theorem primePowerSummatory_eq_primeSummatory {M : Type*} [AddCommMonoid M]
    (w : IdealPrimePower K → M)
    (hw : ∀ A : IdealPrimePower K, ¬ Prime (A : Ideal (𝓞 K)) → w A = 0) (x : ℝ) :
    primePowerSummatory K w x =
      primeSummatory K (fun v ↦ w (IdealPrimePower.ofPrime v)) x := by
  classical
  rw [primePowerSummatory_apply, primeSummatory_apply,
    ← Finset.sum_filter_of_ne (p := fun A : IdealPrimePower K ↦ Prime (A : Ideal (𝓞 K)))
      fun A _ hne ↦ not_not.mp fun h ↦ hne (hw A h),
    primePowersLE_filter_prime]
  exact Finset.sum_image fun v _ w' _ h ↦ HeightOneSpectrum.ext
    (by simpa using congrArg (fun B : IdealPrimePower K ↦ (B : Ideal (𝓞 K))) h)

/-- Prime-power summation distributes over pointwise addition of weights. -/
theorem primePowerSummatory_add {M : Type*} [AddCommMonoid M]
    (w₁ w₂ : IdealPrimePower K → M) (x : ℝ) :
    primePowerSummatory K (w₁ + w₂) x =
      primePowerSummatory K w₁ x + primePowerSummatory K w₂ x :=
  summatory_add _ _ _ x


/-- A pointwise nonnegative real weight has a nonnegative prime-power summatory function. -/
theorem primePowerSummatory_nonneg (w : IdealPrimePower K → ℝ) (hw : ∀ A, 0 ≤ w A) (x : ℝ) :
    0 ≤ primePowerSummatory K w x :=
  summatory_nonneg _ hw x



/-- Below the cutoff `1` there is nothing to sum over the nonzero ideals. -/
theorem idealSummatory_eq_zero_of_lt_one {M : Type*} [AddCommMonoid M]
    (w : (Ideal (𝓞 K))⁰ → M) {x : ℝ} (hx : x < 1) :
    idealSummatory K w x = 0 :=
  summatory_eq_zero_of_lt _ one_le_absNorm_real_of_nonZeroDivisors hx w



variable {K}

namespace MultiplicativeIdealWeight

variable (χ : MultiplicativeIdealWeight K)


end MultiplicativeIdealWeight

variable (K)

open Classical in
/-- The ideals of absolute norm at most `x` and of absolute norm exactly `n` are the whole norm
fibre at `n`, as soon as `n` is at most `⌊x⌋₊`. -/
private theorem idealsLE_filter_absNorm_eq {n : ℕ} {x : ℝ} (hn : n ≤ ⌊x⌋₊) (hx : 0 ≤ x) :
    (idealsLE K x).filter (fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)) = n) =
      normFiber K n := by
  ext I
  simp only [Finset.mem_filter, mem_normLE, mem_normFiber]
  refine ⟨fun hI ↦ hI.2, fun hI ↦ ⟨?_, hI⟩⟩
  rw [hI]
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hx)

/-- **Regrouping an ideal summatory function by absolute norm.** The inclusive sum of a weight over
the nonzero integral ideals of absolute norm at most `x` is the sum, over the natural numbers
`n ≤ ⌊x⌋₊`, of the total mass of the weight on the norm fibre at `n`.

This is the finite form of norm regrouping: it reads a summatory function over ideals as a
partial sum of the `ArithmeticFunction` obtained from the same weight by `TauCeti.normCoeff`. -/
theorem idealSummatory_eq_sum_range_normFiber {M : Type*} [AddCommMonoid M]
    (w : (Ideal (𝓞 K))⁰ → M) (x : ℝ) :
    idealSummatory K w x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), ∑ I ∈ normFiber K n, w I := by
  classical
  rcases lt_or_ge x 1 with hx | hx
  · rw [idealSummatory_eq_zero_of_lt_one K w hx, Nat.floor_eq_zero.mpr hx]
    simp
  · rw [idealSummatory_apply,
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
        (t := Finset.range (⌊x⌋₊ + 1))
        (fun I hI ↦ Finset.mem_range_succ_iff.mpr (Nat.le_floor (by simpa using hI))) w]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [idealsLE_filter_absNorm_eq K (Finset.mem_range_succ_iff.mp hn) (zero_le_one.trans hx)]

/-- **An ideal summatory function is a partial sum of norm coefficients.** The inclusive sum of
`f` over the nonzero integral ideals of absolute norm at most `x` is `∑_{n=1}^{⌊x⌋₊}` of the norm
coefficients of `f`, in the `Finset.Icc 1` form of Mathlib's `LSeries_eq_mul_integral`. -/
theorem idealSummatory_eq_sum_Icc_normCoeff (f : IdealArithmeticFunction K) (x : ℝ) :
    idealSummatory K f x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K f n := by
  rw [idealSummatory_eq_sum_range_normFiber, Nat.range_succ_eq_Icc_zero,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
    normFiber_zero, Finset.sum_empty, zero_add, zero_add]
  exact Finset.sum_congr rfl fun n _ ↦ (normCoeff_eq_sum_normFiber K f n).symm

/-- **An ideal weight concentrated on the prime powers, read as a prime-power weight.** An ideal
weight vanishing off the prime-power ideals has the same summatory function as its restriction to
the prime-power carrier.  This is the ideal-level counterpart of
`TauCeti.primePowerSummatory_eq_primeSummatory`. -/
theorem idealSummatory_eq_primePowerSummatory {M : Type*} [AddCommMonoid M]
    (v : (Ideal (𝓞 K))⁰ → M) (w : IdealPrimePower K → M)
    (hvw : ∀ A : IdealPrimePower K, v (A : (Ideal (𝓞 K))⁰) = w A)
    (hv : ∀ I : (Ideal (𝓞 K))⁰, ¬ IsPrimePow (I : Ideal (𝓞 K)) → v I = 0) (x : ℝ) :
    idealSummatory K v x = primePowerSummatory K w x := by
  classical
  have hmem {I : (Ideal (𝓞 K))⁰} :
      I ∈ (primePowersLE K x).image (fun A : IdealPrimePower K ↦ (A : (Ideal (𝓞 K))⁰)) ↔
        IsPrimePow (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x := by
    simp only [Finset.mem_image, mem_normLE]
    exact ⟨fun ⟨A, hA, hAI⟩ ↦ ⟨hAI ▸ A.property, hAI ▸ hA⟩, fun ⟨h, hI⟩ ↦ ⟨⟨I, h⟩, hI, rfl⟩⟩
  rw [idealSummatory_apply, primePowerSummatory_apply]
  calc ∑ I ∈ idealsLE K x, v I
      = ∑ I ∈ (primePowersLE K x).image
          (fun A : IdealPrimePower K ↦ (A : (Ideal (𝓞 K))⁰)), v I := by
        refine (Finset.sum_subset (fun I hI ↦ by simpa using (hmem.mp hI).2)
          fun I hI hI' ↦ hv I fun h ↦ hI' (hmem.mpr ⟨h, by simpa using hI⟩)).symm
    _ = ∑ A ∈ primePowersLE K x, v (A : (Ideal (𝓞 K))⁰) :=
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
    _ = ∑ A ∈ primePowersLE K x, w A := Finset.sum_congr rfl fun A _ ↦ hvw A

/-! ### The weighted prime counts -/

/-- The logarithmically weighted count of the primes of `S` of absolute norm at most `x`: the
number-field analogue of Chebyshev's `ϑ`. -/
noncomputable def primeTheta (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℝ :=
  primeSummatory K (S.indicator fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) x

/-- The number of primes of `S` of absolute norm at most `x`, as a real number: the number-field
analogue of `π`. -/
noncomputable def primeCount (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℝ :=
  primeSummatory K (S.indicator 1) x

variable {K}
variable {S T : Set (HeightOneSpectrum (𝓞 K))} {x : ℝ}

/-- The logarithmically weighted prime count as an explicit sum over the inclusive carrier. -/
theorem primeTheta_apply (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeTheta K S x =
      ∑ v ∈ primesLE K x, S.indicator (fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) v :=
  by rw [primeTheta, primeSummatory_apply]

/-- The unweighted prime count as an explicit sum over the inclusive carrier. -/
theorem primeCount_apply (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeCount K S x = ∑ v ∈ primesLE K x, S.indicator 1 v := by
  rw [primeCount, primeSummatory_apply]

/-- The count of `S` really is the cardinality of the set of primes of `S` below the cutoff. -/
theorem primeCount_eq_card (S : Set (HeightOneSpectrum (𝓞 K))) [DecidablePred (· ∈ S)] (x : ℝ) :
    primeCount K S x = ((primesLE K x).filter (· ∈ S)).card := by
  rw [primeCount_apply]
  simp [Set.indicator_apply, Finset.sum_boole]




/-- The absolute norm of a height-one prime is positive, as a real number. -/
theorem absNorm_asIdeal_real_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < (Ideal.absNorm v.asIdeal : ℝ) :=
  lt_of_lt_of_le zero_lt_two (two_le_absNorm_asIdeal_real v)

/-- The logarithm of the absolute norm of a height-one prime is positive. -/
theorem log_absNorm_asIdeal_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by linarith [two_le_absNorm_asIdeal_real v])

/-- The logarithm of the absolute norm of a height-one prime is nonnegative. -/
theorem log_absNorm_asIdeal_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  (log_absNorm_asIdeal_pos v).le

/-- **A fixed prime base contributes at most `log x`.** For a finset `F` of prime powers all of
base `v` and of absolute norm at most `x`, the total weight `#F · log N(v)` is at most `log x`:
distinct members of `F` have distinct exponents, and every exponent is at most
`log x / log N(v)`.

This is the counting core shared by the two weighted estimates over a prime fibre, which differ
only in which prime powers they collect: `TauCeti.higherPrimePowerTheta_le_card_primesLE_mul_log`
takes the exponents `k ≥ 2`, `TauCeti.primePsi_le_ncard_mul_log` all `k ≥ 1`. Only `1 ≤ x` and a
common base are needed. -/
theorem card_mul_log_absNorm_le_of_pow_le_of_base_eq (hx : 1 ≤ x) {v : HeightOneSpectrum (𝓞 K)}
    {F : Finset (IdealPrimePower K)}
    (hF : ∀ A ∈ F, ((Ideal.absNorm v.asIdeal : ℝ)) ^ primePowerExponent A ≤ x)
    (hbase : ∀ A ∈ F, primePowerBase A = v) :
    (F.card : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.log x := by
  classical
  have hLpos : 0 < Real.log (Ideal.absNorm v.asIdeal) := log_absNorm_asIdeal_pos v
  have hexpbound : ∀ A ∈ F,
      primePowerExponent A ∈ Finset.Icc 1 ⌊Real.log x / Real.log (Ideal.absNorm v.asIdeal)⌋₊ := by
    intro A hA
    have hlog : (primePowerExponent A : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.log x :=
      Real.le_log_of_pow_le (by linarith [two_le_absNorm_asIdeal_real v]) (hF A hA)
    exact Finset.mem_Icc.mpr
      ⟨primePowerExponent_pos A, Nat.le_floor ((le_div_iff₀ hLpos).mpr hlog)⟩
  have hcard : F.card ≤ ⌊Real.log x / Real.log (Ideal.absNorm v.asIdeal)⌋₊ := by
    refine le_trans (Finset.card_le_card_of_injOn primePowerExponent hexpbound ?_) ?_
    · exact fun A hA B hB h ↦
        idealPrimePower_eq_of_base_eq_of_exponent_eq ((hbase A hA).trans (hbase B hB).symm) h
    · rw [Nat.card_Icc]; omega
  calc (F.card : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ (⌊Real.log x / Real.log (Ideal.absNorm v.asIdeal)⌋₊ : ℝ)
        * Real.log (Ideal.absNorm v.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hLpos.le
    _ ≤ Real.log x := by
        rw [← le_div_iff₀ hLpos]
        exact Nat.floor_le (div_nonneg (Real.log_nonneg hx) hLpos.le)

/-- The logarithmically weighted prime count is nonnegative. -/
theorem primeTheta_nonneg (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : 0 ≤ primeTheta K S x :=
  summatory_nonneg _ (fun v ↦ Set.indicator_nonneg
    (fun v _ ↦ log_absNorm_asIdeal_nonneg v) v) x

/-- The unweighted prime count is nonnegative. -/
theorem primeCount_nonneg (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : 0 ≤ primeCount K S x :=
  summatory_nonneg _ (fun v ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v) x



/-- Enlarging the prime set can only increase the logarithmically weighted count. -/
theorem primeTheta_mono_set (hST : S ⊆ T) (x : ℝ) : primeTheta K S x ≤ primeTheta K T x :=
  summatory_le_summatory _ (fun v ↦ Set.indicator_le_indicator_of_subset hST
    log_absNorm_asIdeal_nonneg v) x






/-- The weighted counts are additive along a disjoint union of prime sets. -/
theorem primeTheta_union (hST : Disjoint S T) (x : ℝ) :
    primeTheta K (S ∪ T) x = primeTheta K S x + primeTheta K T x := by
  rw [primeTheta, Set.indicator_union_of_disjoint hST]
  exact summatory_add _ _ _ x






/-- Chebyshev's trivial comparison: each counted prime contributes at most `log x`. -/
theorem primeTheta_le_primeCount_mul_log (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeTheta K S x ≤ primeCount K S x * Real.log x := by
  rw [primeTheta_apply, primeCount_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [mem_normLE] at hv
  by_cases hS : v ∈ S
  · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, Pi.one_apply, one_mul]
    exact Real.log_le_log (absNorm_asIdeal_real_pos v) hv
  · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS, zero_mul]



open Asymptotics Filter in
/-- **Primes counted below the prime-ideal-theorem order carry negligible weight.** Chebyshev's
comparison spends one factor of `log x` per counted prime, so a count of `o(x / log x)` gives a
weighted sum of `o(x)`.

Stated for an arbitrary prime set, since the argument uses nothing about which primes are counted;
`TauCeti.primeTheta_higherDegreePrimes_isLittleO` is the residue-degree instance. -/
theorem primeTheta_isLittleO_of_primeCount_isLittleO
    (h : primeCount K S =o[atTop] fun x : ℝ ↦ x / Real.log x) :
    primeTheta K S =o[atTop] fun x : ℝ ↦ x := by
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ hx ↦ (Real.log_pos hx).ne'
  have hmul : (fun x : ℝ ↦ primeCount K S x * Real.log x) =o[atTop] fun x : ℝ ↦ x := by
    simpa [mul_comm] using (isLittleO_mul_iff_isLittleO_div hlog).2 h
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun x ↦ ?_)) hmul
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (primeTheta_nonneg _ _)]
  exact (primeTheta_le_primeCount_mul_log _ x).trans (le_abs_self _)




end TauCeti
