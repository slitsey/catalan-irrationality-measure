/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Regroup
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Weight
public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.RamifiedPrimes
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.ArtinSymbol
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Estimates

import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.WeightFiniteOrder

set_option autoImplicit true

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

open UniqueFactorizationMonoid
open TauCeti

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
/-- The value of `galoisCharacterWeight χ` at a single prime: `χ (Frob 𝔭)` at an unramified
maximal `𝔭`, and `0` otherwise. -/
private noncomputable def galoisCharacterPrimeValue (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔭 : Ideal (𝓞 K)) :
    ℂ :=
  -- The unramifiedness clause is spelled out rather than named because it is, character for
  -- character, `artinSymbol`'s `hur` hypothesis: `h.2` is handed to it directly below.
  if h : 𝔭.IsMaximal ∧ ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q then
    have : 𝔭.IsMaximal := h.1
    (χ (artinSymbol (L := L) 𝔭 h.2).out : ℂ)
  else 0

open scoped Classical in
/-- The prime value extended to all ideals completely multiplicatively through the prime
factorization, with the zero ideal sent to `0`. -/
private noncomputable def galoisCharacterWeightFun (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔞 : Ideal (𝓞 K)) :
    ℂ :=
  if 𝔞 = ⊥ then 0
  else ((normalizedFactors 𝔞).map (galoisCharacterPrimeValue (L := L) χ)).prod

/-- The zero ideal has weight `0`. -/
private theorem galoisCharacterWeightFun_bot (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharacterWeightFun (L := L) χ ⊥ = 0 := by
  simp [galoisCharacterWeightFun]

/-- Away from the zero ideal the weight is the factorization product. -/
private theorem galoisCharacterWeightFun_of_ne_bot (χ : (L ≃ₐ[K] L) →* ℂˣ) {𝔞 : Ideal (𝓞 K)}
    (h𝔞 : 𝔞 ≠ ⊥) :
    galoisCharacterWeightFun (L := L) χ 𝔞 =
      ((normalizedFactors 𝔞).map (galoisCharacterPrimeValue (L := L) χ)).prod := by
  simp [galoisCharacterWeightFun, h𝔞]

/-- The unit ideal has weight `1`. -/
private theorem galoisCharacterWeightFun_top (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharacterWeightFun (L := L) χ ⊤ = 1 := by
  rw [galoisCharacterWeightFun_of_ne_bot χ top_ne_bot, ← Ideal.one_eq_top,
    normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]

/-- **Complete multiplicativity.** The weight of a product of ideals is the product of the
weights. -/
private theorem galoisCharacterWeightFun_mul (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔞 𝔟 : Ideal (𝓞 K)) :
    galoisCharacterWeightFun (L := L) χ (𝔞 * 𝔟) =
      galoisCharacterWeightFun (L := L) χ 𝔞 * galoisCharacterWeightFun (L := L) χ 𝔟 := by
  -- Both degenerate cases collapse: `⊥ * 𝔟 = ⊥` and `𝔞 * ⊥ = ⊥`, so each side is `0`.
  rcases eq_or_ne 𝔞 ⊥ with rfl | h𝔞
  · simp [galoisCharacterWeightFun_bot]
  rcases eq_or_ne 𝔟 ⊥ with rfl | h𝔟
  · simp [galoisCharacterWeightFun_bot]
  -- `Ideal.mul_eq_bot`, not `mul_ne_zero`: the latter produces `𝔞 * 𝔟 ≠ 0`, and although `0` and
  -- `⊥` are definitionally equal for ideals they are not syntactically equal, so `rw` cannot
  -- match it against the `⊥` in the definition.
  have hab : 𝔞 * 𝔟 ≠ ⊥ := fun h ↦ (Ideal.mul_eq_bot.mp h).elim h𝔞 h𝔟
  rw [galoisCharacterWeightFun_of_ne_bot χ hab, galoisCharacterWeightFun_of_ne_bot χ h𝔞,
    galoisCharacterWeightFun_of_ne_bot χ h𝔟, normalizedFactors_mul h𝔞 h𝔟,
    Multiset.map_add, Multiset.prod_add]

/-- On a height-one prime the weight is just the single prime value. -/
private theorem galoisCharacterWeightFun_heightOne (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    galoisCharacterWeightFun (L := L) χ 𝔭.asIdeal =
      galoisCharacterPrimeValue (L := L) χ 𝔭.asIdeal := by
  -- The factorization of a prime ideal is the one-element multiset.
  simp only [galoisCharacterWeightFun_of_ne_bot χ 𝔭.ne_bot,
    normalizedFactors_irreducible 𝔭.irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- The weight vanishes at a height-one prime exactly when that prime ramifies in `L`. -/
private theorem galoisCharacterWeightFun_heightOne_eq_zero_iff (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    galoisCharacterWeightFun (L := L) χ 𝔭.asIdeal = 0 ↔ 𝔭 ∈ ramifiedPrimes K L := by
  rw [galoisCharacterWeightFun_heightOne, galoisCharacterPrimeValue, mem_ramifiedPrimes_iff]
  -- A height-one prime is maximal, so the `dite` condition reduces to unramifiedness.
  split_ifs with h
  · exact iff_of_false (Units.ne_zero _) (not_not_intro h.2)
  · exact iff_of_true rfl fun hc ↦ h ⟨𝔭.isMaximal, hc⟩

end NumberField.Chebotarev

open NumberField NumberField.Chebotarev

namespace MonoidHom

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **The ideal weight of a Galois character** `χ`, packaged as a `MultiplicativeIdealWeight`. On a
height-one prime it is `χ (Frob 𝔭)` at the unramified primes and `0` at the ramified ones, extended
to all ideals completely multiplicatively through the prime factorization. -/
noncomputable def galoisCharacterWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    TauCeti.MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun := galoisCharacterWeightFun (L := L) χ
      map_zero' := galoisCharacterWeightFun_bot χ
      map_one' := by simpa using galoisCharacterWeightFun_top (L := L) χ
      map_mul' := galoisCharacterWeightFun_mul χ }
  -- The vanishing set is exactly `ramifiedPrimes K L`, which is already a `Finset`.
  finite_setOf_apply_eq_zero := (ramifiedPrimes K L).finite_toSet.subset fun 𝔭 h𝔭 ↦
    (galoisCharacterWeightFun_heightOne_eq_zero_iff χ 𝔭).mp h𝔭

/-- Defining equation of `galoisCharacterWeight`. -/
private theorem galoisCharacterWeight_apply (χ : (L ≃ₐ[K] L) →* ℂˣ) (𝔞 : Ideal (𝓞 K)) :
    galoisCharacterWeight (L := L) χ 𝔞 = galoisCharacterWeightFun (L := L) χ 𝔞 := (rfl)

/-- **Value at an unramified prime.** At a height-one prime unramified in `L` the weight is `χ` of
the Artin symbol; together with the vanishing at ramified primes and complete multiplicativity this
determines the weight. -/
theorem galoisCharacterWeight_apply_of_unramified (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
    galoisCharacterWeight (L := L) χ 𝔭.asIdeal =
      (χ (artinSymbol (L := L) 𝔭.asIdeal hur).out : ℂ) := by
  rw [galoisCharacterWeight_apply, galoisCharacterWeightFun_heightOne, galoisCharacterPrimeValue]
  -- The `dite` condition holds: a height-one prime is maximal, and `hur` is its second half.
  -- Both branches close by proof irrelevance in the unramifiedness and maximality proofs.
  split_ifs with h
  · rfl
  · exact absurd ⟨𝔭.isMaximal, hur⟩ h

/-- The weight vanishes at a height-one prime exactly when that prime ramifies in `L`. This is what
makes the weight *total*: the bad primes are not left unconstrained, they are pinned to `0`. -/
@[simp]
theorem galoisCharacterWeight_apply_eq_zero_iff (χ : (L ≃ₐ[K] L) →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    galoisCharacterWeight (L := L) χ 𝔭.asIdeal = 0 ↔ 𝔭 ∈ ramifiedPrimes K L := by
  rw [galoisCharacterWeight_apply]
  exact galoisCharacterWeightFun_heightOne_eq_zero_iff χ 𝔭

/-- The bad primes of the weight are exactly the ramified primes. -/
@[simp]
theorem badPrimes_galoisCharacterWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    (galoisCharacterWeight (L := L) χ).badPrimes = ↑(ramifiedPrimes K L) := by
  ext 𝔭
  simpa only [TauCeti.MultiplicativeIdealWeight.mem_badPrimes, Finset.mem_coe] using
    galoisCharacterWeight_apply_eq_zero_iff χ 𝔭

/-- **The weight of the trivial character** is the indicator of the ideals prime to the ramified
primes. Its `L`-series is therefore the Dedekind zeta function of `K` with the Euler factors at the
ramified primes deleted (`TauCeti.LSeries_ofBadPrimes`). -/
@[simp]
theorem galoisCharacterWeight_one :
    galoisCharacterWeight (L := L) (1 : (L ≃ₐ[K] L) →* ℂˣ) =
      TauCeti.MultiplicativeIdealWeight.ofBadPrimes (ramifiedPrimes K L : Set _)
        (ramifiedPrimes K L).finite_toSet := by
  classical
  refine TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_
  rw [TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply, Ideal.isPrimeTo_asIdeal_iff,
    Finset.mem_coe]
  by_cases h : 𝔭 ∈ ramifiedPrimes K L
  · simp only [h, not_true_eq_false, ↓reduceIte]
    exact (galoisCharacterWeight_apply_eq_zero_iff _ 𝔭).mpr h
  · simp only [h, not_false_eq_true, ↓reduceIte]
    rw [galoisCharacterWeight_apply_of_unramified _ 𝔭
        (not_not.mp (mt (mem_ramifiedPrimes_iff 𝔭).mpr h)), MonoidHom.one_apply, Units.val_one]

/-- **The weight of a product of characters is the product of their weights.** Both sides vanish
at the ramified primes and agree with `χ ψ` of the Artin symbol at the others. The weight of the
trivial character is not the trivial weight (`galoisCharacterWeight_one`), so this is
multiplicativity without a unit. -/
@[simp]
theorem galoisCharacterWeight_mul (χ ψ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharacterWeight (L := L) (χ * ψ) =
      galoisCharacterWeight (L := L) χ * galoisCharacterWeight (L := L) ψ := by
  refine TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_
  rw [TauCeti.MultiplicativeIdealWeight.mul_apply]
  by_cases h : 𝔭 ∈ ramifiedPrimes K L
  · simp only [(galoisCharacterWeight_apply_eq_zero_iff _ 𝔭).mpr h, mul_zero]
  · have hur := not_not.mp (mt (mem_ramifiedPrimes_iff 𝔭).mpr h)
    rw [galoisCharacterWeight_apply_of_unramified _ 𝔭 hur,
      galoisCharacterWeight_apply_of_unramified _ 𝔭 hur,
      galoisCharacterWeight_apply_of_unramified _ 𝔭 hur, MonoidHom.mul_apply, Units.val_mul]

/-- **The weight of a Galois character is unitary.** Its values have modulus `1` at every
unramified prime, and `0` at the ramified ones — which is exactly the `UnitaryIdealWeight`
contract, `badPrimes` being the ramified set by `badPrimes_galoisCharacterWeight`.

The underlying weight is `galoisCharacterWeight χ` itself, by
`val_galoisCharacterUnitaryWeight`. No hypothesis beyond multiplicativity is placed on `χ`; in
particular it is not assumed to take values in the unit circle. -/
noncomputable def galoisCharacterUnitaryWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    TauCeti.UnitaryIdealWeight K :=
  TauCeti.UnitaryIdealWeight.ofPowEqOne (galoisCharacterWeight (L := L) χ)
    (n := Nat.card (L ≃ₐ[K] L)) Nat.card_pos.ne' (fun 𝔭 h𝔭 ↦ by
      have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q := by
        by_contra h
        exact h𝔭 (by simpa [badPrimes_galoisCharacterWeight] using
          (NumberField.Chebotarev.mem_ramifiedPrimes_iff (L := L) 𝔭).mpr h)
      rw [galoisCharacterWeight_apply_of_unramified χ 𝔭 hur, ← Units.val_pow_eq_pow_val,
        ← map_pow, pow_card_eq_one', map_one, Units.val_one])

/-- The unitary packaging has the same underlying weight. -/
@[simp]
theorem val_galoisCharacterUnitaryWeight (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    (galoisCharacterUnitaryWeight (L := L) χ).val = galoisCharacterWeight (L := L) χ := by
  simp [galoisCharacterUnitaryWeight]



end MonoidHom
