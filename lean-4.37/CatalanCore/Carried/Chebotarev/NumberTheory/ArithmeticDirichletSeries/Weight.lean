/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Away
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Basic
public import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Norm.AbsNorm

set_option autoImplicit true

public section

namespace TauCeti

open NumberField IsDedekindDomain nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-!
### The general carrier of completely multiplicative ideal weights
-/

/-- A **multiplicative ideal weight** on a number field `K`: a completely multiplicative
complex-valued function on *all* integral ideals of `𝓞 K`, packaged as a monoid-with-zero
homomorphism `Ideal (𝓞 K) →*₀ ℂ`, which kills only finitely many height-one primes.

Being a `→*₀` forces the value `0` at the zero ideal `⊥` and the value `1` at `⊤`; the
finiteness condition is what makes the associated Euler product have finitely many bad local
factors. This carrier is *degree one*: its value at a prime power `𝔭 ^ n` is forced to be
`χ 𝔭 ^ n`, so it excludes the ideal Möbius function and any coefficient system whose
prime-power values are independent local data. -/
structure MultiplicativeIdealWeight (K : Type*) [Field K] [NumberField K] where
  /-- The underlying completely multiplicative map on all integral ideals. -/
  toMonoidWithZeroHom : Ideal (𝓞 K) →*₀ ℂ
  /-- Only finitely many height-one primes are killed. -/
  finite_setOf_apply_eq_zero :
    {𝔭 : HeightOneSpectrum (𝓞 K) | toMonoidWithZeroHom 𝔭.asIdeal = 0}.Finite

namespace MultiplicativeIdealWeight

instance : FunLike (MultiplicativeIdealWeight K) (Ideal (𝓞 K)) ℂ where
  coe χ := χ.toMonoidWithZeroHom
  coe_injective χ ψ h := by
    cases χ; cases ψ
    congr 1
    exact DFunLike.coe_injective h

instance : MonoidWithZeroHomClass (MultiplicativeIdealWeight K) (Ideal (𝓞 K)) ℂ where
  map_zero χ := χ.toMonoidWithZeroHom.map_zero
  map_one χ := χ.toMonoidWithZeroHom.map_one
  map_mul χ := χ.toMonoidWithZeroHom.map_mul

@[simp]
theorem coe_toMonoidWithZeroHom (χ : MultiplicativeIdealWeight K) :
    ⇑χ.toMonoidWithZeroHom = ⇑χ := rfl

@[ext]
theorem ext {χ ψ : MultiplicativeIdealWeight K} (h : ∀ I, χ I = ψ I) : χ = ψ :=
  DFunLike.ext _ _ h

/-- **The zero-ideal law.** Every multiplicative ideal weight kills the zero ideal, so no
weight is the everywhere-one function on all ideals. -/
@[simp]
theorem apply_bot (χ : MultiplicativeIdealWeight K) : χ ⊥ = 0 := map_zero χ

@[simp]
theorem apply_top (χ : MultiplicativeIdealWeight K) : χ ⊤ = 1 := by
  simpa using map_one χ

/-- A multiplicative ideal weight is determined by its values at the height-one primes: every
nonzero ideal of `𝓞 K` is a product of them. -/
theorem ext_heightOneSpectrum {χ ψ : MultiplicativeIdealWeight K}
    (h : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), χ 𝔭.asIdeal = ψ 𝔭.asIdeal) : χ = ψ := by
  ext I
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [map_zero, map_zero]
  | h₂ x hx => rw [Ideal.isUnit_iff.mp hx, apply_top, apply_top]
  | h₃ a p _ hp ih =>
    rw [_root_.map_mul, _root_.map_mul, ih, h ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩]

/-- The **bad primes** of an ideal weight: the height-one primes it kills. This is a derived,
canonically determined accessor, not extra data. -/
def badPrimes (χ : MultiplicativeIdealWeight K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | χ 𝔭.asIdeal = 0}

@[simp]
theorem mem_badPrimes {χ : MultiplicativeIdealWeight K} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ χ.badPrimes ↔ χ 𝔭.asIdeal = 0 := Iff.rfl

theorem finite_badPrimes (χ : MultiplicativeIdealWeight K) : χ.badPrimes.Finite :=
  χ.finite_setOf_apply_eq_zero

/-- An ideal is **good** for `χ` when it is prime to the bad primes of `χ`. In particular a
good ideal is nonzero, even when `χ` has no bad primes at all. -/
abbrev IsGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) : Prop :=
  Ideal.IsPrimeTo I χ.badPrimes

/-- **A completely multiplicative ideal weight is nonzero exactly on the good ideals.** Thus the
good ideals are precisely the nonvanishing locus of the weight. -/
theorem apply_ne_zero_iff_isGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ I ≠ 0 ↔ χ.IsGood I := by
  constructor
  · intro h
    apply Ideal.isPrimeTo_iff.mpr
    constructor
    · exact fun hbot ↦ h (by simp [hbot])
    · intro 𝔭 h𝔭 ⟨J, hJ⟩
      apply h
      rw [hJ, map_mul, mem_badPrimes.mp h𝔭, zero_mul]
  · intro hI
    refine hI.induction_on (by simp) fun 𝔭 J h𝔭 _ ih ↦ ?_
    exact (map_mul χ _ _).trans_ne (mul_ne_zero h𝔭 ih)

theorem apply_eq_zero_iff_not_isGood (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ I = 0 ↔ ¬ χ.IsGood I := by
  rw [← not_ne_iff, χ.apply_ne_zero_iff_isGood]

/-!
### Constructors and operations
-/

section Operations

variable {S : Set (HeightOneSpectrum (𝓞 K))}

open scoped Classical in
/-- The **indicator weight** of a finite set `S` of height-one primes: the value is `1` on the
ideals prime to `S` and `0` elsewhere. Its bad primes are exactly `S`, and `ofBadPrimes ∅` is
the trivial weight `1`. -/
noncomputable def ofBadPrimes (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun I := if Ideal.IsPrimeTo I S then 1 else 0
      map_zero' := by simp
      map_one' := by simp [Ideal.one_eq_top]
      map_mul' I J := by
        by_cases h : Ideal.IsPrimeTo (I * J) S
        · simp [h, (Ideal.isPrimeTo_mul_iff.mp h).1, (Ideal.isPrimeTo_mul_iff.mp h).2]
        · rcases not_and_or.mp (fun hc ↦ h (Ideal.isPrimeTo_mul_iff.mpr hc)) with h' | h' <;>
            simp [h, h'] }
  finite_setOf_apply_eq_zero := by
    convert hS using 1
    ext 𝔭
    simp

open scoped Classical in
/-- Defining equation of `TauCeti.MultiplicativeIdealWeight.ofBadPrimes`; its body is not
exposed. -/
@[simp]
theorem ofBadPrimes_apply (hS : S.Finite) (I : Ideal (𝓞 K)) :
    ofBadPrimes S hS I = if Ideal.IsPrimeTo I S then 1 else 0 := (rfl)

@[simp]
theorem badPrimes_ofBadPrimes (hS : S.Finite) : (ofBadPrimes S hS).badPrimes = S := by
  ext 𝔭
  simp [badPrimes, ofBadPrimes_apply]


/-- The pointwise product of two multiplicative ideal weights. -/
noncomputable instance : Mul (MultiplicativeIdealWeight K) where
  mul χ ψ :=
    { toMonoidWithZeroHom := χ.toMonoidWithZeroHom * ψ.toMonoidWithZeroHom
      finite_setOf_apply_eq_zero := by
        refine (χ.finite_badPrimes.union ψ.finite_badPrimes).subset fun 𝔭 h𝔭 ↦ ?_
        -- the product of two `→*₀` is built from the product of the underlying `→*`, so the
        -- value of the product is computed by `MonoidHom.mul_apply`
        have hzero : χ 𝔭.asIdeal * ψ 𝔭.asIdeal = 0 :=
          (MonoidHom.mul_apply χ.toMonoidWithZeroHom.toMonoidHom
            ψ.toMonoidWithZeroHom.toMonoidHom 𝔭.asIdeal).symm.trans h𝔭
        exact mul_eq_zero.mp hzero }

@[simp]
theorem mul_apply (χ ψ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    (χ * ψ) I = χ I * ψ I := (rfl)

/-- The trivial multiplicative ideal weight. -/
noncomputable instance : One (MultiplicativeIdealWeight K) where
  one :=
    { toMonoidWithZeroHom := 1
      finite_setOf_apply_eq_zero := by
        refine Set.finite_empty.subset fun 𝔭 h𝔭 ↦ ?_
        exact 𝔭.ne_bot (MonoidWithZeroHom.one_apply_eq_zero_iff.mp h𝔭) }

/-- The trivial weight is the indicator of the nonzero ideals. -/
@[simp]
theorem one_apply (I : Ideal (𝓞 K)) :
    (1 : MultiplicativeIdealWeight K) I = if I = ⊥ then 0 else 1 :=
  MonoidWithZeroHom.one_apply_def I


@[simp]
theorem badPrimes_mul (χ ψ : MultiplicativeIdealWeight K) :
    (χ * ψ).badPrimes = χ.badPrimes ∪ ψ.badPrimes := by
  ext 𝔭
  simp [badPrimes, mul_eq_zero]

/-- The pointwise product of multiplicative ideal weights, with the trivial weight as unit. It is
not the Dirichlet convolution of ideal arithmetic functions, which is
`TauCeti.IdealArithmeticFunction.convolution`. -/
noncomputable instance : CommMonoid (MultiplicativeIdealWeight K) where
  mul_assoc χ ψ ω := by ext I; simp [mul_assoc]
  one_mul χ := by
    ext I
    rcases eq_or_ne I ⊥ with rfl | hI
    · simp
    · simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]
  mul_one χ := by
    ext I
    rcases eq_or_ne I ⊥ with rfl | hI
    · simp
    · simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]
  mul_comm χ ψ := by ext I; simp [mul_comm]

/-- A positive power of a weight is computed pointwise. The exponent must be nonzero: `χ ^ 0` is
the trivial weight, which vanishes at `⊥`, while `χ ⊥ ^ 0 = 1`. -/
@[simp]
theorem pow_apply (χ : MultiplicativeIdealWeight K) {n : ℕ} (hn : n ≠ 0) (I : Ideal (𝓞 K)) :
    (χ ^ n) I = χ I ^ n := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | h
    · rw [zero_add, pow_one, pow_one]
    · rw [pow_succ, pow_succ, TauCeti.MultiplicativeIdealWeight.mul_apply, ih h]



open scoped Classical in
/-- **Extension by zero of a character on `integralIdealsAway S`**: extend a homomorphism
`f : integralIdealsAway S →* ℂˣ` by zero on all ideals not prime to `S`, producing a completely
multiplicative ideal weight whose bad primes are precisely `S`. -/
noncomputable def ofIntegralIdealsAway (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) S →* ℂˣ) :
    MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun I :=
        if h : Ideal.IsPrimeTo I (S : Set (HeightOneSpectrum (𝓞 K))) then
          (f ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr h⟩ : ℂ)
        else 0
      map_zero' := by simp
      map_one' := by
        simp only [Ideal.one_eq_top, Ideal.isPrimeTo_top, dite_true]
        have htop : (⟨⊤, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
            Ideal.isPrimeTo_top⟩ :
              NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) S) = 1 :=
          Subtype.ext Ideal.one_eq_top.symm
        rw [htop, map_one, Units.val_one]
      map_mul' I J := by
        by_cases h : Ideal.IsPrimeTo (I * J) (S : Set (HeightOneSpectrum (𝓞 K)))
        · obtain ⟨hI, hJ⟩ := Ideal.isPrimeTo_mul_iff.mp h
          simp only [h, hI, hJ, dite_true]
          exact_mod_cast map_mul f
            ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩
            ⟨J, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hJ⟩
        · rcases not_and_or.mp (fun hc ↦ h (Ideal.isPrimeTo_mul_iff.mpr hc)) with h' | h' <;>
            simp [h, h'] }
  finite_setOf_apply_eq_zero := by
    convert S.finite_toSet using 1
    ext 𝔭
    simp

open scoped Classical in
/-- Defining equation of `TauCeti.MultiplicativeIdealWeight.ofIntegralIdealsAway`. -/
theorem ofIntegralIdealsAway_apply {S : Finset (HeightOneSpectrum (𝓞 K))}
    (f : NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) S →* ℂˣ) (I : Ideal (𝓞 K)) :
    ofIntegralIdealsAway S f I =
      if h : Ideal.IsPrimeTo I (S : Set (HeightOneSpectrum (𝓞 K))) then
        (f ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr h⟩ : ℂ)
      else 0 :=
  (rfl)

/-- On an ideal prime to `S`, `ofIntegralIdealsAway S f` evaluates `f`. -/
@[simp]
theorem ofIntegralIdealsAway_apply_of_isPrimeTo {S : Finset (HeightOneSpectrum (𝓞 K))}
    (f : NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) S →* ℂˣ) {I : Ideal (𝓞 K)}
    (hI : Ideal.IsPrimeTo I (S : Set (HeightOneSpectrum (𝓞 K)))) :
    ofIntegralIdealsAway S f I =
      (f ⟨I, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI⟩ : ℂ) := by
  classical
  simp [ofIntegralIdealsAway_apply, hI]

/-- On an ideal not prime to `S`, `ofIntegralIdealsAway S f` vanishes. -/
@[simp]
theorem ofIntegralIdealsAway_apply_of_not_isPrimeTo {S : Finset (HeightOneSpectrum (𝓞 K))}
    (f : NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) S →* ℂˣ) {I : Ideal (𝓞 K)}
    (hI : ¬ Ideal.IsPrimeTo I (S : Set (HeightOneSpectrum (𝓞 K)))) :
    ofIntegralIdealsAway S f I = 0 := by
  classical
  simp [ofIntegralIdealsAway_apply, hI]

/-- The bad primes of `ofIntegralIdealsAway S f` are precisely `S`. -/
@[simp]
theorem badPrimes_ofIntegralIdealsAway {S : Finset (HeightOneSpectrum (𝓞 K))}
    (f : NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) S →* ℂˣ) :
    (ofIntegralIdealsAway S f).badPrimes = S := by
  classical
  ext 𝔭
  simp [badPrimes, ofIntegralIdealsAway_apply]




/-- **Restriction away from a finite set of primes**: `χ` is left unchanged on the ideals prime
to `S` and set to `0` on the others. -/
noncomputable def restrictAway (χ : MultiplicativeIdealWeight K)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) : MultiplicativeIdealWeight K :=
  χ * ofBadPrimes S hS

open scoped Classical in
@[simp]
theorem restrictAway_apply (χ : MultiplicativeIdealWeight K) (hS : S.Finite) (I : Ideal (𝓞 K)) :
    χ.restrictAway S hS I = if Ideal.IsPrimeTo I S then χ I else 0 := by
  by_cases h : Ideal.IsPrimeTo I S <;> simp [restrictAway, ofBadPrimes_apply, h]

@[simp]
theorem badPrimes_restrictAway (χ : MultiplicativeIdealWeight K) (hS : S.Finite) :
    (χ.restrictAway S hS).badPrimes = χ.badPrimes ∪ S := by
  simp [restrictAway]



/-- Restricting the trivial weight away from `S` gives the indicator weight of ideals prime to
every prime in `S`. -/
@[simp]
theorem one_restrictAway (hS : S.Finite) :
    (1 : MultiplicativeIdealWeight K).restrictAway S hS = ofBadPrimes S hS :=
  one_mul _


/-- The **conjugate weight** `I ↦ conj (χ I)`. -/
def conj (χ : MultiplicativeIdealWeight K) : MultiplicativeIdealWeight K where
  toMonoidWithZeroHom := ((starRingEnd ℂ) : ℂ →+* ℂ).toMonoidWithZeroHom.comp
    χ.toMonoidWithZeroHom
  finite_setOf_apply_eq_zero := χ.finite_badPrimes.subset fun 𝔭 h𝔭 ↦ by
    simpa [badPrimes, MonoidWithZeroHom.comp_apply] using h𝔭

@[simp]
theorem conj_apply (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 K)) :
    χ.conj I = starRingEnd ℂ (χ I) := (rfl)

@[simp]
theorem badPrimes_conj (χ : MultiplicativeIdealWeight K) : χ.conj.badPrimes = χ.badPrimes := by
  ext 𝔭
  simp [badPrimes]

@[simp]
theorem conj_conj (χ : MultiplicativeIdealWeight K) : χ.conj.conj = χ := by
  ext I
  simp

/-- Conjugation is multiplicative for the pointwise product. -/
@[simp]
theorem conj_mul (χ ψ : MultiplicativeIdealWeight K) : (χ * ψ).conj = χ.conj * ψ.conj := by
  ext I
  simp

/-- Conjugation is the `star` of the weights, as for `MulChar`, `TauCeti.IdealArithmeticFunction`
and `TauCeti.EulerProductData`: an involution which is multiplicative, the product being
commutative. -/
instance : StarMul (MultiplicativeIdealWeight K) where
  star := conj
  star_involutive := conj_conj
  star_mul χ ψ := (conj_mul χ ψ).trans (mul_comm _ _)










/-- A weight **is trivial on its good ideals** when it takes the value `1` at every ideal prime
to its bad primes; equivalently it is a norm twist on its good ideals with parameter `0`
(`TauCeti.MultiplicativeIdealWeight.isNormTwistOnGood_zero_iff`). -/
def IsTrivialOnGood (χ : MultiplicativeIdealWeight K) : Prop :=
  ∀ I : Ideal (𝓞 K), χ.IsGood I → χ I = 1

/-- A weight trivial on its good ideals takes the value `1` at each of them. -/
@[simp]
theorem IsTrivialOnGood.apply_eq_one {χ : MultiplicativeIdealWeight K} (h : χ.IsTrivialOnGood)
    {I : Ideal (𝓞 K)} (hI : χ.IsGood I) : χ I = 1 :=
  h I hI


/-- The trivial weight is trivial on its good ideals, which are all the nonzero ideals. -/
theorem isTrivialOnGood_one : (1 : MultiplicativeIdealWeight K).IsTrivialOnGood :=
  fun _ hI ↦ by rw [TauCeti.MultiplicativeIdealWeight.one_apply]; simp [hI.ne_bot]








end Operations

/-!
### Passage to the general carrier, and the zero-ideal rejection test
-/

/-- The ideal arithmetic function underlying an ideal weight: its restriction to the nonzero
ideals. -/
def toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) : IdealArithmeticFunction K :=
  IdealArithmeticFunction.restrict χ

@[simp]
theorem toIdealArithmeticFunction_apply (χ : MultiplicativeIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ I :=
  IdealArithmeticFunction.restrict_apply _ I



/-- The ideal arithmetic function underlying a completely multiplicative ideal weight is
multiplicative on relatively prime ideals. -/
theorem isMultiplicative_toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) :
    χ.toIdealArithmeticFunction.IsMultiplicative := by
  constructor <;> simp

/-- An ideal weight is recovered from its restriction to the nonzero ideals by extending by
zero: the zero-ideal law `χ ⊥ = 0` is exactly what makes this work. -/
@[simp]
theorem zeroExtend_toIdealArithmeticFunction (χ : MultiplicativeIdealWeight K) :
    χ.toIdealArithmeticFunction.zeroExtend = ⇑χ :=
  IdealArithmeticFunction.zeroExtend_restrict χ.apply_bot

theorem toIdealArithmeticFunction_injective :
    Function.Injective
      (toIdealArithmeticFunction : MultiplicativeIdealWeight K → IdealArithmeticFunction K) := by
  intro χ ψ h
  exact DFunLike.coe_injective (by
    rw [← zeroExtend_toIdealArithmeticFunction χ, ← zeroExtend_toIdealArithmeticFunction ψ, h])

@[simp]
theorem toIdealArithmeticFunction_one :
    (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction = 1 := by
  ext I
  have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  simp [TauCeti.MultiplicativeIdealWeight.one_apply, hI]



section Transport

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
  {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **Transport along an isomorphism of fields.** An isomorphism `e : K ≃+* L` carries a
multiplicative ideal weight on `K` to one on `L`, by pulling ideals of `𝓞 L` back to `𝓞 K`
along `NumberField.RingOfIntegers.mapRingEquiv e`. -/
noncomputable def map (e : K ≃+* L) (χ : MultiplicativeIdealWeight K) :
    MultiplicativeIdealWeight L where
  toMonoidWithZeroHom := χ.toMonoidWithZeroHom.comp
    (Ideal.mapHom (RingOfIntegers.mapRingEquiv e).symm).toMonoidWithZeroHom
  finite_setOf_apply_eq_zero := by
    refine (χ.finite_badPrimes.image
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e))).subset fun 𝔮 h𝔮 ↦ ?_
    refine ⟨_, ?_, Equiv.apply_symm_apply _ 𝔮⟩
    rw [mem_badPrimes, HeightOneSpectrum.asIdeal_equivOfRingEquiv_symm]
    simpa [badPrimes, ← Ideal.map_symm] using h𝔮

@[simp]
theorem map_apply (e : K ≃+* L) (χ : MultiplicativeIdealWeight K) (I : Ideal (𝓞 L)) :
    map e χ I = χ (Ideal.comap (RingOfIntegers.mapRingEquiv e) I) :=
  congrArg ⇑χ (Ideal.map_symm (RingOfIntegers.mapRingEquiv e))

/-- **The bad primes transport too**: they are carried along by the induced bijection of
height-one spectra. -/
@[simp]
theorem badPrimes_map (e : K ≃+* L) (χ : MultiplicativeIdealWeight K) :
    (map e χ).badPrimes =
      HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) '' χ.badPrimes := by
  ext 𝔮
  rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, mem_badPrimes, mem_badPrimes,
    HeightOneSpectrum.asIdeal_equivOfRingEquiv_symm, map_apply]

@[simp]
theorem toIdealArithmeticFunction_map (e : K ≃+* L) (χ : MultiplicativeIdealWeight K) :
    (map e χ).toIdealArithmeticFunction =
      IdealArithmeticFunction.map e χ.toIdealArithmeticFunction :=
  IdealArithmeticFunction.zeroExtend_injective <| funext fun I ↦ by
    rw [zeroExtend_toIdealArithmeticFunction, IdealArithmeticFunction.zeroExtend_map,
      zeroExtend_toIdealArithmeticFunction, map_apply]



@[simp]
theorem map_one (e : K ≃+* L) : map e (1 : MultiplicativeIdealWeight K) = 1 :=
  toIdealArithmeticFunction_injective <| by
    rw [toIdealArithmeticFunction_map, toIdealArithmeticFunction_one,
      IdealArithmeticFunction.map_one, toIdealArithmeticFunction_one]

@[simp]
theorem map_mul (e : K ≃+* L) (χ ψ : MultiplicativeIdealWeight K) :
    map e (χ * ψ) = map e χ * map e ψ := by
  ext I
  rw [map_apply, TauCeti.MultiplicativeIdealWeight.mul_apply,
    TauCeti.MultiplicativeIdealWeight.mul_apply, map_apply, map_apply]








end Transport

end MultiplicativeIdealWeight

/-!
### The unitary subtype
-/

/-- A **unitary ideal weight**: a multiplicative ideal weight whose values have modulus `1`
away from its bad primes. Finite-order Hecke characters land here
(`TauCeti.UnitaryIdealWeight.ofPowEqOne`), and so do the purely imaginary norm twists
(`TauCeti.UnitaryIdealWeight.normTwist`); a norm twist with `Re z ≠ 0` does not
(`TauCeti.UnitaryIdealWeight.norm_normTwist_apply_ne_one`). -/
abbrev UnitaryIdealWeight (K : Type*) [Field K] [NumberField K] : Type _ :=
  {χ : MultiplicativeIdealWeight K //
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭 ∉ χ.badPrimes → ‖χ 𝔭.asIdeal‖ = 1}

namespace UnitaryIdealWeight

/-- **A unitary weight has modulus one on every good ideal**, extending its defining condition
from good primes to the entire good-ideal locus. -/
theorem norm_eq_one (χ : UnitaryIdealWeight K) {I : Ideal (𝓞 K)} (hI : χ.val.IsGood I) :
    ‖χ.val I‖ = 1 := by
  refine hI.induction_on (by simp) fun 𝔭 J h𝔭 _ ih ↦ ?_
  rw [map_mul, norm_mul, χ.property 𝔭 h𝔭, ih, one_mul]

-- Source. The statement and its proof follow `DirichletCharacter.norm_le_one` in Mathlib's
-- `Mathlib/NumberTheory/DirichletCharacter/Bounds.lean`, transposed from a Dirichlet character on
-- `ZMod n` to a unitary ideal weight: the case split there is on `IsUnit a` and closes with
-- `map_nonunit`, here it is on `MultiplicativeIdealWeight.IsGood` and closes with
-- `apply_eq_zero_iff_not_isGood`.

/-- **A unitary weight is bounded by one on every ideal.** The bound is unconditional: it carries
no goodness hypothesis, so a comparison indexed by all of `(Ideal (𝓞 K))⁰` can apply it termwise.
`norm_eq_one` is sharper where it applies, but obliges the caller to split that index type first;
this is the form a convergence estimate wants. -/
theorem norm_le_one (χ : UnitaryIdealWeight K) (I : Ideal (𝓞 K)) : ‖χ.val I‖ ≤ 1 := by
  by_cases hI : χ.val.IsGood I
  · exact (norm_eq_one χ hI).le
  · rw [(MultiplicativeIdealWeight.apply_eq_zero_iff_not_isGood χ.val I).mpr hI, norm_zero]
    exact zero_le_one

end UnitaryIdealWeight

/-- A weight trivial on its good ideals is unitary, so it is bounded by one on every ideal
(`TauCeti.UnitaryIdealWeight.norm_le_one`). -/
theorem MultiplicativeIdealWeight.IsTrivialOnGood.norm_apply_le_one
    {χ : MultiplicativeIdealWeight K} (h : χ.IsTrivialOnGood) {I : Ideal (𝓞 K)} : ‖χ I‖ ≤ 1 :=
  UnitaryIdealWeight.norm_le_one
    ⟨χ, fun _ h𝔭 ↦ by rw [h.apply_eq_one (Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭), norm_one]⟩ I

namespace UnitaryIdealWeight

/-- The trivial weight is unitary. -/
noncomputable instance : One (UnitaryIdealWeight K) :=
  ⟨1, fun 𝔭 _ ↦ by simp [MultiplicativeIdealWeight.one_apply, 𝔭.ne_bot]⟩

@[simp]
theorem val_one : (1 : UnitaryIdealWeight K).val = 1 := rfl

/-- The pointwise product of unitary weights is unitary. -/
noncomputable instance : Mul (UnitaryIdealWeight K) where
  mul χ ψ :=
    ⟨χ.val * ψ.val, fun 𝔭 h𝔭 ↦ by
      rw [MultiplicativeIdealWeight.badPrimes_mul, Set.mem_union, not_or] at h𝔭
      rw [TauCeti.MultiplicativeIdealWeight.mul_apply, norm_mul, χ.property 𝔭 h𝔭.1,
          ψ.property 𝔭 h𝔭.2,
        one_mul]⟩

@[simp]
theorem val_mul (χ ψ : UnitaryIdealWeight K) : (χ * ψ).val = χ.val * ψ.val := rfl

/-- Pointwise multiplication makes the unitary weights a commutative monoid. -/
noncomputable instance : CommMonoid (UnitaryIdealWeight K) where
  mul_assoc χ ψ ω := Subtype.ext (by simp only [val_mul]; exact mul_assoc _ _ _)
  one_mul χ := Subtype.ext (by simp only [val_mul, val_one]; exact one_mul _)
  mul_one χ := Subtype.ext (by simp only [val_mul, val_one]; exact mul_one _)
  mul_comm χ ψ := Subtype.ext (by simp only [val_mul]; exact mul_comm _ _)

@[simp]
theorem val_pow (χ : UnitaryIdealWeight K) (n : ℕ) : (χ ^ n).val = χ.val ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_one]
  | succ n ih => rw [pow_succ, pow_succ, val_mul, ih]

/-- **Finite-order weights are unitary.** If a positive power of `χ` takes the value `1` at
every good prime — as for a finite-order Hecke character — then `χ` is unitary. -/
def ofPowEqOne (χ : MultiplicativeIdealWeight K) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭 ∉ χ.badPrimes → χ 𝔭.asIdeal ^ n = 1) :
    UnitaryIdealWeight K :=
  ⟨χ, fun 𝔭 h𝔭 ↦ Complex.norm_eq_one_of_pow_eq_one (h 𝔭 h𝔭) hn⟩










/-- The conjugate of a unitary weight is unitary. -/
def conj (χ : UnitaryIdealWeight K) : UnitaryIdealWeight K :=
  ⟨χ.val.conj, fun 𝔭 h𝔭 ↦ by
    rw [MultiplicativeIdealWeight.badPrimes_conj] at h𝔭
    simpa using χ.property 𝔭 h𝔭⟩

@[simp]
theorem val_conj (χ : UnitaryIdealWeight K) : (conj χ).val = χ.val.conj := (rfl)

/-- Conjugation of unitary weights is an involution. -/
@[simp]
theorem conj_conj (χ : UnitaryIdealWeight K) : conj (conj χ) = χ := Subtype.ext <| by simp

/-- Conjugation of unitary weights is multiplicative for the pointwise product. -/
@[simp]
theorem conj_mul (χ ψ : UnitaryIdealWeight K) : conj (χ * ψ) = conj χ * conj ψ :=
  Subtype.ext (by
    rw [val_conj, val_mul, val_mul, val_conj, val_conj, MultiplicativeIdealWeight.conj_mul])

/-- Conjugation is the `star` of the unitary weights, restricting that of
`TauCeti.MultiplicativeIdealWeight`: an involution which is multiplicative, the product being
commutative. -/
instance : StarMul (UnitaryIdealWeight K) where
  star := conj
  star_involutive := conj_conj
  star_mul χ ψ := (conj_mul χ ψ).trans (mul_comm _ _)


/-- Restricting a unitary weight away from a finite set of primes keeps it unitary: the
restricted weight is unchanged at the primes that are good for it. -/
noncomputable def restrictAway (χ : UnitaryIdealWeight K) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) : UnitaryIdealWeight K :=
  ⟨χ.val.restrictAway S hS, fun 𝔭 h𝔭 ↦ by
    rw [MultiplicativeIdealWeight.badPrimes_restrictAway, Set.mem_union, not_or] at h𝔭
    rw [MultiplicativeIdealWeight.restrictAway_apply]
    simp [h𝔭.2, χ.property 𝔭 h𝔭.1]⟩

@[simp]
theorem val_restrictAway (χ : UnitaryIdealWeight K) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : (restrictAway χ S hS).val = χ.val.restrictAway S hS := (rfl)



section Transport

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

/-- **Transport along an isomorphism of fields preserves unitarity**: the transported weight has
the same values as `χ`, read off at the corresponding primes. -/
noncomputable def map (e : K ≃+* L) (χ : UnitaryIdealWeight K) : UnitaryIdealWeight L :=
  ⟨MultiplicativeIdealWeight.map e χ.val, fun 𝔮 h𝔮 ↦ by
    rw [MultiplicativeIdealWeight.badPrimes_map, Equiv.image_eq_preimage_symm,
      Set.mem_preimage] at h𝔮
    rw [MultiplicativeIdealWeight.map_apply,
      ← HeightOneSpectrum.asIdeal_equivOfRingEquiv_symm]
    exact χ.property _ h𝔮⟩

@[simp]
theorem val_map (e : K ≃+* L) (χ : UnitaryIdealWeight K) :
    (map e χ).val = MultiplicativeIdealWeight.map e χ.val := (rfl)




@[simp]
theorem map_mul (e : K ≃+* L) (χ ψ : UnitaryIdealWeight K) :
    map e (χ * ψ) = map e χ * map e ψ :=
  Subtype.ext (by
    rw [val_map, val_mul, val_mul, val_map, val_map, MultiplicativeIdealWeight.map_mul])







end Transport

/-- The ideal arithmetic function underlying a unitary weight: the restriction of the
underlying multiplicative weight to the nonzero ideals. -/
def toIdealArithmeticFunction (χ : UnitaryIdealWeight K) : IdealArithmeticFunction K :=
  χ.val.toIdealArithmeticFunction

@[simp]
theorem toIdealArithmeticFunction_apply (χ : UnitaryIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    χ.toIdealArithmeticFunction I = χ.val I :=
  MultiplicativeIdealWeight.toIdealArithmeticFunction_apply χ.val I

/-- The ideal arithmetic function of a unitary weight agrees with that of its underlying
multiplicative weight. -/
theorem toIdealArithmeticFunction_eq_val (χ : UnitaryIdealWeight K) :
    χ.toIdealArithmeticFunction = χ.val.toIdealArithmeticFunction := (rfl)




/-- The trivial unitary weight restricts to the constant-one ideal arithmetic function. -/
@[simp]
theorem toIdealArithmeticFunction_one :
    (1 : UnitaryIdealWeight K).toIdealArithmeticFunction = 1 := by
  rw [toIdealArithmeticFunction, val_one,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_one]


end UnitaryIdealWeight

end TauCeti
