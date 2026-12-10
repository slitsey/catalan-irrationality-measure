/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.HigherPrimePowers
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Trivial
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup
import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Norm.AbsNorm

set_option autoImplicit true

public section

namespace TauCeti

open Filter _root_.NumberField
open scoped Asymptotics nonZeroDivisors _root_.NumberField
open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-! ### The standard logarithmic prime-power weight -/

/-- The **standard logarithmic prime-power weight**: the value `log N(𝔭)` at the prime power
`𝔭 ^ k`, for every `k ≥ 1`.  Unlike `TauCeti.higherPrimePowerWeight` it does not vanish on the
primes themselves, so its summatory function is Chebyshev's `ψ` rather than `ψ - ϑ`. -/
noncomputable def primePowerWeight (A : IdealPrimePower K) : ℝ :=
  Real.log (Ideal.absNorm (primePowerBase A).asIdeal)

/-- The standard logarithmic prime-power weight is the real part of the ideal von Mangoldt
function of Layer 2, restricted to the prime powers. -/
theorem primePowerWeight_eq_vonMangoldt_re (A : IdealPrimePower K) :
    primePowerWeight A = (IdealArithmeticFunction.vonMangoldt (A : (Ideal (𝓞 K))⁰)).re := by
  rw [primePowerWeight, IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
    (prime_primePowerBase A) (primePowerExponent_pos A)
    (primePowerBase_pow_primePowerExponent A), Complex.ofReal_re]

/-- On a prime-power ideal the ideal von Mangoldt function is the standard logarithmic weight,
as a complex number. -/
@[simp]
theorem vonMangoldt_eq_primePowerWeight (A : IdealPrimePower K) :
    (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A =
      (primePowerWeight A : ℂ) :=
  Complex.ext (by rw [primePowerWeight_eq_vonMangoldt_re, Complex.ofReal_re])
    (by rw [IdealArithmeticFunction.vonMangoldt_im, Complex.ofReal_im])

/-- The standard logarithmic prime-power weight is positive. -/
theorem primePowerWeight_pos (A : IdealPrimePower K) : 0 < primePowerWeight A :=
  log_absNorm_asIdeal_pos (primePowerBase A)

/-- The standard logarithmic prime-power weight is nonnegative. -/
theorem primePowerWeight_nonneg (A : IdealPrimePower K) : 0 ≤ primePowerWeight A :=
  (primePowerWeight_pos A).le

/-- On a prime the standard weight is the logarithm of its own absolute norm. -/
@[simp]
theorem primePowerWeight_ofPrime (v : HeightOneSpectrum (𝓞 K)) :
    primePowerWeight (IdealPrimePower.ofPrime v) = Real.log (Ideal.absNorm v.asIdeal) := by
  rw [primePowerWeight, primePowerBase_ofPrime]

/-- Away from the primes the two prime-power weights agree: `TauCeti.higherPrimePowerWeight` is
the standard weight with its exponent-one part deleted. -/
theorem higherPrimePowerWeight_of_not_prime {A : IdealPrimePower K}
    (hA : ¬ Prime (A : Ideal (𝓞 K))) :
    higherPrimePowerWeight A = primePowerWeight A :=
  higherPrimePowerWeight_of_two_le_primePowerExponent (two_le_primePowerExponent hA)

/-! ### Chebyshev's `ψ` -/

variable (K) in
/-- **Chebyshev's `ψ` for a set of prime ideals**: the inclusive sum of `log N(𝔭)` over the prime
powers `𝔭 ^ k` of absolute norm at most `x` whose base `𝔭` lies in `S`, with every exponent
`k ≥ 1` present. -/
noncomputable def primePsi (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℝ :=
  primePowerSummatory K
    ({A : IdealPrimePower K | primePowerBase A ∈ S}.indicator primePowerWeight) x

variable {S : Set (HeightOneSpectrum (𝓞 K))} {x δ : ℝ}

/-- Chebyshev's `ψ` as an explicit sum over the inclusive prime-power carrier. -/
theorem primePsi_apply (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primePsi K S x = ∑ A ∈ primePowersLE K x,
      {A : IdealPrimePower K | primePowerBase A ∈ S}.indicator primePowerWeight A := by
  rw [primePsi, primePowerSummatory_apply]


/-- Chebyshev's `ψ` is nonnegative. -/
theorem primePsi_nonneg (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : 0 ≤ primePsi K S x :=
  primePowerSummatory_nonneg K _
    (fun A ↦ Set.indicator_nonneg (fun A _ ↦ primePowerWeight_nonneg A) A) x



/-- **Splitting the exponent-one part off a restricted prime-power sum.**  For a set `T` of prime
powers containing exactly the primes of `S`, the summatory function of the standard logarithmic
weight restricted to `T` exceeds `ϑ` by the higher-prime-power sum over `T`. -/
theorem primePowerSummatory_indicator_sub_primeTheta (T : Set (IdealPrimePower K))
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hTS : ∀ v : HeightOneSpectrum (𝓞 K), IdealPrimePower.ofPrime v ∈ T ↔ v ∈ S) (x : ℝ) :
    primePowerSummatory K (T.indicator primePowerWeight) x - primeTheta K S x =
      primePowerSummatory K (T.indicator higherPrimePowerWeight) x := by
  have hsplit : T.indicator primePowerWeight
      = T.indicator (primePowerWeight - higherPrimePowerWeight)
        + T.indicator higherPrimePowerWeight := by
    rw [← Set.indicator_add', sub_add_cancel]
  have hzero : ∀ A : IdealPrimePower K, ¬ Prime (A : Ideal (𝓞 K)) →
      T.indicator (primePowerWeight - higherPrimePowerWeight) A = 0 := fun A hA ↦ by
    simp [higherPrimePowerWeight_of_not_prime hA]
  have hexp : primePowerSummatory K
      (T.indicator (primePowerWeight - higherPrimePowerWeight)) x = primeTheta K S x := by
    rw [primePowerSummatory_eq_primeSummatory K _ hzero, primeSummatory_apply, primeTheta_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem ((hTS v).mpr hv), Set.indicator_of_mem hv, Pi.sub_apply,
        higherPrimePowerWeight_of_prime (IdealPrimePower.prime_ofPrime v), sub_zero,
        primePowerWeight_ofPrime]
    · rw [Set.indicator_of_notMem (fun h ↦ hv ((hTS v).mp h)), Set.indicator_of_notMem hv]
  rw [hsplit, primePowerSummatory_add, hexp, add_sub_cancel_left]

/-- **The difference between `ψ` and `ϑ` is the higher-prime-power sum.**  Both sides run over the
prime powers whose base lies in `S`; the exponent-one part of `ψ` is exactly `ϑ`. -/
theorem primePsi_sub_primeTheta (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primePsi K S x - primeTheta K S x =
      primePowerSummatory K
        ({A : IdealPrimePower K | primePowerBase A ∈ S}.indicator higherPrimePowerWeight) x := by
  rw [primePsi]
  exact primePowerSummatory_indicator_sub_primeTheta _ S (fun v ↦ by simp) x

/-- Chebyshev's `ϑ` never exceeds `ψ`. -/
theorem primeTheta_le_primePsi (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeTheta K S x ≤ primePsi K S x := by
  rw [← sub_nonneg, primePsi_sub_primeTheta]
  exact primePowerSummatory_nonneg K _
    (fun A ↦ Set.indicator_nonneg (fun A _ ↦ higherPrimePowerWeight_nonneg A) A) x

/-! ### Removing the higher prime powers -/




/-- **For `x ≥ 1`, a finite set of primes contributes at most `#S · log x` to `ψ`.** Fibring over
the prime base, the exponents `k ≥ 1` with `N(𝔭) ^ k ≤ x` contribute at most `log x` in total for
each of the finitely many `𝔭`.

A counting argument can therefore discard a finite exceptional set of primes — those ramifying in
an extension, say, or lying above such — at a cost of `O(log x)`.

The fibre step is `TauCeti.card_mul_log_absNorm_le_of_pow_le_of_base_eq`, which bounds the total
weight of the prime powers over a single base by `log x`. -/
theorem primePsi_le_ncard_mul_log (hS : S.Finite) (hx : 1 ≤ x) :
    primePsi K S x ≤ S.ncard * Real.log x := by
  classical
  set T := (primePowersLE K x).filter (fun A ↦ primePowerBase A ∈ S) with hTdef
  have hmemT : ∀ A ∈ T, ((Ideal.absNorm (primePowerBase A).asIdeal : ℝ)) ^ primePowerExponent A
      ≤ x ∧ primePowerBase A ∈ S := by
    intro A hA
    rw [hTdef, Finset.mem_filter] at hA
    exact ⟨mem_primePowersLE_iff.mp hA.1, hA.2⟩
  have hsub : T ⊆ primePowersLE K x := Finset.filter_subset _ _
  have hzero : ∀ A ∈ primePowersLE K x, A ∉ T →
      {A : IdealPrimePower K | primePowerBase A ∈ S}.indicator primePowerWeight A = 0 := by
    intro A hA hAT
    refine Set.indicator_of_notMem ?_ _
    intro hmem
    exact hAT (Finset.mem_filter.mpr ⟨hA, hmem⟩)
  have hsum : primePsi K S x = ∑ A ∈ T, Real.log (Ideal.absNorm (primePowerBase A).asIdeal) := by
    rw [primePsi_apply, ← Finset.sum_subset hsub hzero]
    exact Finset.sum_congr rfl fun A hA ↦
      Set.indicator_of_mem (by simpa using (hmemT A hA).2) _
  have hmaps : ∀ A ∈ T, primePowerBase A ∈ hS.toFinset := fun A hA ↦ by
    simpa using (hmemT A hA).2
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to' hmaps
    (fun v ↦ Real.log (Ideal.absNorm v.asIdeal))]
  refine (Finset.sum_le_card_nsmul _ _ (Real.log x) ?_).trans ?_
  · intro v _
    rw [Finset.sum_const, nsmul_eq_mul]
    exact card_mul_log_absNorm_le_of_pow_le_of_base_eq hx (fun A hA ↦ by
      obtain ⟨hle, -⟩ := hmemT A (Finset.mem_of_mem_filter _ hA)
      rwa [(Finset.mem_filter.mp hA).2] at hle)
      (fun A hA ↦ (Finset.mem_filter.mp hA).2)
  · rw [nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

open Asymptotics in
/-- **A finite set of primes is `O(log x)` for `ψ`**, the asymptotic form of the bound above. -/
theorem primePsi_isBigO_log_of_finite (hS : S.Finite) :
    primePsi K S =O[atTop] Real.log := by
  refine IsBigO.of_bound S.ncard ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (primePsi_nonneg _ _),
    abs_of_nonneg (Real.log_nonneg hx)]
  exact primePsi_le_ncard_mul_log hS hx

open Asymptotics in
/-- **A finite set of primes is negligible for `ψ`**, the form the total discard estimate sums. -/
theorem primePsi_isLittleO_of_finite (hS : S.Finite) :
    primePsi K S =o[atTop] fun x : ℝ ↦ x :=
  (primePsi_isBigO_log_of_finite hS).trans_isLittleO Real.isLittleO_log_id_atTop




























end TauCeti
