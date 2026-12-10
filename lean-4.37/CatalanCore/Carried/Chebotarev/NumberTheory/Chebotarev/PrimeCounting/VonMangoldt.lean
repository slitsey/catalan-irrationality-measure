/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.Algebra.Group.Conj
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Prime.PowerIndex
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup
public import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Norm.AbsNorm
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Trivial

set_option autoImplicit true

public section

namespace NumberField.Chebotarev

open Filter TauCeti
open scoped Asymptotics nonZeroDivisors NumberField
open IsDedekindDomain (HeightOneSpectrum)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

variable (K L) in
/-- The prime powers whose powered Artin class is `C`. A prime power `𝔭 ^ j` is included when
`𝔭` is unramified in `L` and `(artinSymbol 𝔭) ^ j = C`. -/
def frobeniusPrimePowerSet (C : ConjClasses (L ≃ₐ[K] L)) : Set (IdealPrimePower K) :=
  {A | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (primePowerBase A).asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q,
    artinSymbol (primePowerBase A).asIdeal hur ^ primePowerExponent A = C}

/-- Membership in `frobeniusPrimePowerSet`, unfolded. -/
@[simp]
theorem mem_frobeniusPrimePowerSet_iff {A : IdealPrimePower K}
    {C : ConjClasses (L ≃ₐ[K] L)} :
    A ∈ frobeniusPrimePowerSet K L C ↔
      ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (primePowerBase A).asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q,
        artinSymbol (primePowerBase A).asIdeal hur ^ primePowerExponent A = C :=
  Iff.rfl

/-- With an unramifiedness proof fixed, membership in the powered Frobenius fibre is the stated
equality of conjugacy classes. In particular, membership is independent of that proof. -/
theorem mem_frobeniusPrimePowerSet_iff_artinSymbol_pow_eq {A : IdealPrimePower K}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (primePowerBase A).asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (C : ConjClasses (L ≃ₐ[K] L)) :
    A ∈ frobeniusPrimePowerSet K L C ↔
      artinSymbol (primePowerBase A).asIdeal hur ^ primePowerExponent A = C :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hur, h⟩⟩

-- Not `@[simp]`: `mem_frobeniusPrimePowerSet_iff` together with `primePowerBase_ofPrime`,
-- `primePowerExponent_ofPrime` and `ConjClasses.pow_one` already rewrites the left-hand side.
/-- At exponent one, the powered Frobenius fibre is the ordinary Frobenius prime set. -/
theorem ofPrime_mem_frobeniusPrimePowerSet_iff {𝔭 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses (L ≃ₐ[K] L)} :
    IdealPrimePower.ofPrime 𝔭 ∈ frobeniusPrimePowerSet K L C ↔
      𝔭 ∈ frobeniusPrimeSet K L C := by
  simp only [mem_frobeniusPrimePowerSet_iff, primePowerBase_ofPrime,
    primePowerExponent_ofPrime, ConjClasses.pow_one, mem_frobeniusPrimeSet_iff]

variable (K L) in
/-- The logarithmic weight on prime powers selected by their powered Artin class. -/
noncomputable def frobeniusPrimePowerWeight (C : ConjClasses (L ≃ₐ[K] L))
    (A : IdealPrimePower K) : ℝ :=
  (frobeniusPrimePowerSet K L C).indicator primePowerWeight A

/-- A prime power in the `C`-fibre has weight `log N(𝔭)`. -/
@[simp]
theorem frobeniusPrimePowerWeight_of_mem {C : ConjClasses (L ≃ₐ[K] L)}
    {A : IdealPrimePower K} (hA : A ∈ frobeniusPrimePowerSet K L C) :
    frobeniusPrimePowerWeight K L C A = primePowerWeight A := by
  rw [frobeniusPrimePowerWeight, Set.indicator_of_mem hA]

/-- A prime power whose powered Artin class is `C` contributes its full logarithmic weight.
This exposes the power in the filter: the unpowered Artin class need not equal `C`. -/
theorem frobeniusPrimePowerWeight_of_artinSymbol_pow_eq {A : IdealPrimePower K}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (primePowerBase A).asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) {C : ConjClasses (L ≃ₐ[K] L)}
    (hC : artinSymbol (primePowerBase A).asIdeal hur ^ primePowerExponent A = C) :
    frobeniusPrimePowerWeight K L C A = primePowerWeight A :=
  frobeniusPrimePowerWeight_of_mem
    ((mem_frobeniusPrimePowerSet_iff_artinSymbol_pow_eq hur C).mpr hC)

/-- A prime power outside the `C`-fibre has weight zero. -/
@[simp]
theorem frobeniusPrimePowerWeight_of_notMem {C : ConjClasses (L ≃ₐ[K] L)}
    {A : IdealPrimePower K} (hA : A ∉ frobeniusPrimePowerSet K L C) :
    frobeniusPrimePowerWeight K L C A = 0 :=
  Set.indicator_of_notMem hA _

/-- The powered Frobenius von Mangoldt weight is nonnegative. -/
theorem frobeniusPrimePowerWeight_nonneg (C : ConjClasses (L ≃ₐ[K] L))
    (A : IdealPrimePower K) : 0 ≤ frobeniusPrimePowerWeight K L C A :=
  Set.indicator_nonneg (fun _ _ ↦ primePowerWeight_nonneg _) A

/-- The powered Frobenius weight is bounded by the unrestricted von Mangoldt weight. -/
theorem frobeniusPrimePowerWeight_le (C : ConjClasses (L ≃ₐ[K] L))
    (A : IdealPrimePower K) : frobeniusPrimePowerWeight K L C A ≤ primePowerWeight A :=
  Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ primePowerWeight_nonneg A)


variable (K L) in
/-- Chebyshev's `ψ` restricted by powered Frobenius class: the inclusive sum of `log N(𝔭)` over
`𝔭 ^ j` of norm at most `x` for which `(artinSymbol 𝔭) ^ j = C`. -/
noncomputable def frobeniusPsi (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : ℝ :=
  primePowerSummatory K (frobeniusPrimePowerWeight K L C) x

variable (K L) in
/-- Chebyshev's `ϑ` restricted to the primes whose unpowered Artin class is `C`. -/
noncomputable def frobeniusTheta (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : ℝ :=
  primeTheta K (frobeniusPrimeSet K L C) x



/-- `frobeniusPsi` as an explicit sum over the inclusive prime-power carrier. -/
theorem frobeniusPsi_apply (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    frobeniusPsi K L C x =
      ∑ A ∈ primePowersLE K x, frobeniusPrimePowerWeight K L C A := by
  rw [frobeniusPsi, primePowerSummatory_apply]

/-- `frobeniusTheta` as an explicit sum over the inclusive prime carrier. -/
theorem frobeniusTheta_apply (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    frobeniusTheta K L C x =
      ∑ 𝔭 ∈ primesLE K x, (frobeniusPrimeSet K L C).indicator
        (fun v ↦ Real.log (Ideal.absNorm v.asIdeal : ℝ)) 𝔭 := by
  rw [frobeniusTheta, primeTheta_apply]

/-- The Frobenius `ϑ` function is the generic logarithmically weighted prime count of its
Frobenius prime set. -/
theorem frobeniusTheta_def (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    frobeniusTheta K L C x = primeTheta K (frobeniusPrimeSet K L C) x := by
  rw [frobeniusTheta]


/-- The Frobenius `ψ` function is nonnegative. -/
theorem frobeniusPsi_nonneg (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    0 ≤ frobeniusPsi K L C x :=
  primePowerSummatory_nonneg K _ (frobeniusPrimePowerWeight_nonneg C) x




variable (K L) in
/-- The powered Frobenius weight on nonzero ideals, extended by zero away from prime powers. -/
noncomputable def frobeniusVonMangoldtWeight (C : ConjClasses (L ≃ₐ[K] L))
    (I : (Ideal (𝓞 K))⁰) : ℝ := by
  classical
  exact if hI : IsPrimePow (I : Ideal (𝓞 K)) then
      frobeniusPrimePowerWeight K L C ⟨I, hI⟩ else 0

/-- On the prime-power carrier, the ideal weight is the powered Frobenius weight. -/
@[simp]
theorem frobeniusVonMangoldtWeight_idealPrimePower (C : ConjClasses (L ≃ₐ[K] L))
    (A : IdealPrimePower K) :
    frobeniusVonMangoldtWeight K L C (A : (Ideal (𝓞 K))⁰) =
      frobeniusPrimePowerWeight K L C A := by
  simp [frobeniusVonMangoldtWeight, A.property]

/-- The ideal weight vanishes away from prime-power ideals. -/
@[simp]
theorem frobeniusVonMangoldtWeight_eq_zero_of_not_isPrimePow
    (C : ConjClasses (L ≃ₐ[K] L)) {I : (Ideal (𝓞 K))⁰}
    (hI : ¬ IsPrimePow (I : Ideal (𝓞 K))) : frobeniusVonMangoldtWeight K L C I = 0 := by
  simp [frobeniusVonMangoldtWeight, hI]

/-- The ideal weight is nonnegative. -/
theorem frobeniusVonMangoldtWeight_nonneg (C : ConjClasses (L ≃ₐ[K] L))
    (I : (Ideal (𝓞 K))⁰) : 0 ≤ frobeniusVonMangoldtWeight K L C I := by
  classical
  by_cases hI : IsPrimePow (I : Ideal (𝓞 K))
  · simpa [frobeniusVonMangoldtWeight, hI] using
      frobeniusPrimePowerWeight_nonneg (K := K) (L := L) C ⟨I, hI⟩
  · simp [frobeniusVonMangoldtWeight, hI]

variable (K L) in
/-- The Frobenius von Mangoldt coefficient at `n`: the sum of `log N(𝔭)` over prime powers
`𝔭 ^ j` of absolute norm `n` whose `j`-th powered Artin class is `C`. -/
noncomputable def frobeniusVonMangoldtCoeff (C : ConjClasses (L ≃ₐ[K] L)) :
    ArithmeticFunction ℝ where
  toFun n := ∑ I ∈ normFiber K n, frobeniusVonMangoldtWeight K L C I
  map_zero' := by rw [normFiber_zero, Finset.sum_empty]

/-- The Frobenius von Mangoldt coefficient is the sum of its ideal weights over the norm fibre. -/
theorem frobeniusVonMangoldtCoeff_apply (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) :
    frobeniusVonMangoldtCoeff K L C n =
      ∑ I ∈ normFiber K n, frobeniusVonMangoldtWeight K L C I :=
  (rfl)

/-- Frobenius von Mangoldt coefficients are nonnegative. -/
theorem frobeniusVonMangoldtCoeff_nonneg (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) :
    0 ≤ frobeniusVonMangoldtCoeff K L C n := by
  rw [frobeniusVonMangoldtCoeff_apply]
  exact Finset.sum_nonneg fun I _ ↦ frobeniusVonMangoldtWeight_nonneg C I

-- The powered filter is exercised here: this is the term a definition filtering on
-- `artinSymbol 𝔭 = C` alone would lose. The order-four configuration is not vacuous —
-- `ConjClasses.mk_ne_mk_of_orderOf_ne` separates the two classes for *every* element of order
-- four, its square having order two, and the cyclic group of order four realises such an element
-- concretely.

/-- The Frobenius von Mangoldt coefficient vanishes unless its index is a prime power. -/
theorem frobeniusVonMangoldtCoeff_eq_zero_of_not_isPrimePow
    (C : ConjClasses (L ≃ₐ[K] L)) {n : ℕ} (hn : ¬ IsPrimePow n) :
    frobeniusVonMangoldtCoeff K L C n = 0 := by
  rw [frobeniusVonMangoldtCoeff_apply]
  refine Finset.sum_eq_zero fun I hI ↦
    frobeniusVonMangoldtWeight_eq_zero_of_not_isPrimePow C fun h ↦ hn ?_
  rw [← (mem_normFiber K).mp hI]
  exact isPrimePow_absNorm ⟨I, h⟩



/-- Frobenius `ψ` is the inclusive partial sum of the Frobenius von Mangoldt coefficients. -/
theorem frobeniusPsi_eq_sum_range (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    frobeniusPsi K L C x =
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), frobeniusVonMangoldtCoeff K L C n := by
  rw [frobeniusPsi,
    ← idealSummatory_eq_primePowerSummatory K (frobeniusVonMangoldtWeight K L C)
      (frobeniusPrimePowerWeight K L C) (frobeniusVonMangoldtWeight_idealPrimePower C)
      (fun _ hI ↦ frobeniusVonMangoldtWeight_eq_zero_of_not_isPrimePow C hI),
    idealSummatory_eq_sum_range_normFiber]
  exact Finset.sum_congr rfl fun n _ ↦ (frobeniusVonMangoldtCoeff_apply C n).symm

/-- Frobenius `ψ` is the sum of its von Mangoldt coefficients indexed from `1`. -/
theorem frobeniusPsi_eq_sum_Icc (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    frobeniusPsi K L C x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, frobeniusVonMangoldtCoeff K L C n := by
  rw [frobeniusPsi_eq_sum_range, Nat.range_succ_eq_Icc_zero,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊), Finset.sum_insert (by simp),
    frobeniusVonMangoldtCoeff_eq_zero_of_not_isPrimePow _ not_isPrimePow_zero, zero_add]
  simp only [zero_add]

/-- The gap between the Frobenius `ψ` and `ϑ` functions is exactly the sum of the higher
prime-power weight over the `C`-fibre. -/
theorem frobeniusPsi_sub_frobeniusTheta_eq_primePowerSummatory (C : ConjClasses (L ≃ₐ[K] L))
    (x : ℝ) :
    frobeniusPsi K L C x - frobeniusTheta K L C x =
      primePowerSummatory K
        ((frobeniusPrimePowerSet K L C).indicator higherPrimePowerWeight) x := by
  -- `frobeniusPrimePowerWeight K L C` unfolds to `(frobeniusPrimePowerSet K L C).indicator
  -- primePowerWeight`, the restricted standard weight the generic splitting lemma expects.
  rw [frobeniusPsi, frobeniusTheta]
  exact primePowerSummatory_indicator_sub_primeTheta _ _
    (fun 𝔭 ↦ ofPrime_mem_frobeniusPrimePowerSet_iff) x

/-- The higher prime powers make a nonnegative contribution to Frobenius `ψ`. -/
theorem frobeniusTheta_le_frobeniusPsi (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    frobeniusTheta K L C x ≤ frobeniusPsi K L C x := by
  rw [← sub_nonneg, frobeniusPsi_sub_frobeniusTheta_eq_primePowerSummatory]
  exact primePowerSummatory_nonneg K _
    (fun A ↦ Set.indicator_nonneg (fun A _ ↦ higherPrimePowerWeight_nonneg A) A) x


/-- The higher-prime-power contribution to Frobenius `ψ` is `o(x)`. -/
theorem frobeniusPsi_sub_frobeniusTheta_isLittleO (C : ConjClasses (L ≃ₐ[K] L)) :
    (fun x ↦ frobeniusPsi K L C x - frobeniusTheta K L C x) =o[atTop]
      fun x : ℝ ↦ x := by
  simpa only [frobeniusPsi_sub_frobeniusTheta_eq_primePowerSummatory] using
    primePowerSummatory_isLittleO_of_le_higherPrimePowerWeight K fun A ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg
        (fun A _ ↦ higherPrimePowerWeight_nonneg A) A), one_mul]
      exact Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ higherPrimePowerWeight_nonneg A

end NumberField.Chebotarev
