/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.RingOfIntegers.Transport
import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Basic

set_option autoImplicit true

public section

namespace TauCeti

open NumberField nonZeroDivisors

variable (K : Type*) [Field K]

/-- An **ideal arithmetic function** over a field `K`: a complex-valued function on the nonzero
ideals of `𝓞 K`.

The domain is `(Ideal (𝓞 K))⁰`, Mathlib's non-zero-divisor submonoid. Since the ring of integers is
a domain, its elements are exactly the ideals different from `⊥`. For number fields, keeping `⊥`
out of the carrier ensures that later divisor sums use only the nonzero-ideal factorization
theory. -/
abbrev IdealArithmeticFunction := (Ideal (𝓞 K))⁰ → ℂ

namespace IdealArithmeticFunction

variable {K}

/-- An ideal arithmetic function is multiplicative when it takes the unit ideal to `1` and
respects products of relatively prime nonzero ideals. This is weaker than the complete
multiplicativity carried by `MultiplicativeIdealWeight`. -/
structure IsMultiplicative (f : IdealArithmeticFunction K) : Prop where
  /-- A multiplicative ideal arithmetic function takes the unit ideal to `1`. -/
  map_one : f 1 = 1
  /-- A multiplicative ideal arithmetic function respects products of relatively prime ideals. -/
  map_mul_of_isRelPrime {I J : (Ideal (𝓞 K))⁰}
    (hIJ : IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K))) : f (I * J) = f I * f J


/-- Pointwise products of multiplicative ideal arithmetic functions are multiplicative. -/
theorem IsMultiplicative.mul {f g : IdealArithmeticFunction K}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f * g).IsMultiplicative := by
  refine ⟨by simp [hf.map_one, hg.map_one], fun hIJ ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf.map_mul_of_isRelPrime hIJ,
    hg.map_mul_of_isRelPrime hIJ]
  ring

/-- Complex conjugation preserves multiplicativity of ideal arithmetic functions. -/
theorem IsMultiplicative.star {f : IdealArithmeticFunction K} (hf : f.IsMultiplicative) :
    (star f).IsMultiplicative := by
  refine ⟨by simp [hf.map_one], fun hIJ ↦ ?_⟩
  simp only [Pi.star_apply, hf.map_mul_of_isRelPrime hIJ, star_mul']

section Factorization

open IsDedekindDomain (HeightOneSpectrum)

variable {f : IdealArithmeticFunction K}


variable [NumberField K]


end Factorization

/-- Extend an ideal arithmetic function to all integral ideals by assigning zero to `⊥`.

Use `zeroExtend_bot` and `zeroExtend_coe` to simplify its two characteristic cases, rather than
unfolding this definition. -/
noncomputable def zeroExtend (f : IdealArithmeticFunction K) : Ideal (𝓞 K) → ℂ := fun I =>
  Function.extend Subtype.val f 0 I


/-- Restrict a function on all integral ideals to the nonzero ideals. -/
def restrict (g : Ideal (𝓞 K) → ℂ) : IdealArithmeticFunction K := fun I => g I

@[simp]
theorem restrict_apply (g : Ideal (𝓞 K) → ℂ) (I : (Ideal (𝓞 K))⁰) : restrict g I = g I := by
  simp [restrict]

/-- The zero extension is zero at the zero ideal. -/
@[simp]
theorem zeroExtend_bot (f : IdealArithmeticFunction K) : f.zeroExtend ⊥ = 0 := by
  simp [zeroExtend]

/-- Away from `⊥`, the zero extension is the original ideal arithmetic function. -/
@[simp]
theorem zeroExtend_of_ne (f : IdealArithmeticFunction K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    f.zeroExtend I = f ⟨I, by simpa using hI⟩ := by
  rw [zeroExtend]
  exact Function.extend_val_apply (by simpa using hI)



/-- Extending a restriction recovers a function on all ideals exactly when it vanishes at `⊥`. -/
@[simp]
theorem zeroExtend_restrict {g : Ideal (𝓞 K) → ℂ} (hg : g ⊥ = 0) :
    (restrict g).zeroExtend = g := by
  funext I
  by_cases hI : I = ⊥
  · simpa [hI] using hg.symm
  · simp [hI]


/-- Zero extension is injective: its values on nonzero ideals retain the entire function. -/
theorem zeroExtend_injective :
    Function.Injective (zeroExtend : IdealArithmeticFunction K → Ideal (𝓞 K) → ℂ) :=
  Function.extend_injective
    (f := (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K))) Subtype.val_injective
      (0 : Ideal (𝓞 K) → ℂ)













section Transport

variable {L M : Type*} [Field L] [Field M]

/-- **Transport along an isomorphism of fields.** An isomorphism `e : K ≃+* L` carries an ideal
arithmetic function for `K` to one for `L`: the value at a nonzero ideal of `𝓞 L` is the value
of `f` at its preimage in `𝓞 K` under `NumberField.RingOfIntegers.mapRingEquiv e`. -/
noncomputable def map (e : K ≃+* L) (f : IdealArithmeticFunction K) :
    IdealArithmeticFunction L := fun J ↦
  f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L)))

/-- Defining equation of `TauCeti.IdealArithmeticFunction.map`: the value at a nonzero ideal
of `𝓞 L` is the zero extension of `f` at its preimage in `𝓞 K`. -/
@[simp]
theorem map_apply (e : K ≃+* L) (f : IdealArithmeticFunction K) (J : (Ideal (𝓞 L))⁰) :
    map e f J = f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L))) :=
  (rfl)

/-- **Transport is compatible with extension by zero**: both extensions send an ideal of `𝓞 L`
to the value of `f` at its preimage in `𝓞 K`, the zero ideal included. -/
@[simp]
theorem zeroExtend_map (e : K ≃+* L) (f : IdealArithmeticFunction K) (I : Ideal (𝓞 L)) :
    (map e f).zeroExtend I =
      f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) I) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [zeroExtend_bot, Ideal.comap_bot_of_injective _
      (RingOfIntegers.mapRingEquiv e).injective, zeroExtend_bot]
  · rw [zeroExtend_of_ne _ hI]
    rfl







/-- Transport preserves the pointwise one function. -/
@[simp]
theorem map_one (e : K ≃+* L) : map e (1 : IdealArithmeticFunction K) = 1 := by
  ext J
  have hJ : Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L)) ≠ ⊥ := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp J.property ((Ideal.comap_mapRingEquiv_eq_bot_iff _ e).mp h)
  simp [hJ]






end Transport

end IdealArithmeticFunction

end TauCeti
