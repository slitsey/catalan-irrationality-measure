/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Basic
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Basic
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Congruence
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.SInteger.Congruence
public import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.CoprimeCoset

set_option autoImplicit true


public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Reduction modulo the finite part -/

/-- **The reduction of an element that is a unit at the finite part of `𝔪`**: the class modulo
`𝔪.finitePart` of a numerator in any presentation `x = a / b` with `b ≡ 1 mod 𝔪.finitePart`.  The
class does not depend on the presentation (`residue_eq`). -/
noncomputable def residue (𝔪 : Modulus K) : primeToSubgroup 𝔪 →* 𝓞 K ⧸ 𝔪.finitePart where
  toFun x := 𝔪.finitePart.sIntegerToQuotient (K := K)
    ⟨((x : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp x.property v (by simpa using hv)).le⟩
  map_one' := map_one (𝔪.finitePart.sIntegerToQuotient (K := K))
  map_mul' x y := map_mul (𝔪.finitePart.sIntegerToQuotient (K := K))
    ⟨((x : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp x.property v (by simpa using hv)).le⟩
    ⟨((y : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp y.property v (by simpa using hv)).le⟩


/-- **The reduction is computed by any presentation with denominator congruent to one.** -/
theorem residue_eq {𝔪 : Modulus K} (x : primeToSubgroup 𝔪) {a b : 𝓞 K}
    (hb : b - 1 ∈ 𝔪.finitePart)
    (hab : algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K b * ((x : Kˣ) : K)) :
    residue 𝔪 x = Ideal.Quotient.mk 𝔪.finitePart a := by
  exact 𝔪.finitePart.sIntegerToQuotient_eq _ hb hab

/-- **Reduction modulo the finite part of a modulus**, as a homomorphism from the elements that are
units at the primes dividing `𝔪.finitePart` to the residue units.  This is the carrier of the
residue-unit factor in the ray class number formula. -/
noncomputable def residueHom (𝔪 : Modulus K) :
    primeToSubgroup 𝔪 →* (𝓞 K ⧸ 𝔪.finitePart)ˣ :=
  MonoidHom.toHomUnits (residue 𝔪)

@[simp] theorem coe_residueHom (𝔪 : Modulus K) (x : primeToSubgroup 𝔪) :
    ((residueHom 𝔪 x : (𝓞 K ⧸ 𝔪.finitePart)ˣ) : 𝓞 K ⧸ 𝔪.finitePart) = residue 𝔪 x :=
  MonoidHom.coe_toHomUnits _ x

/-- **Reduction to one is exactly congruence to one at the primes dividing the finite part.**  The
reduction carries the finite conditions of `IsCongrOne` and nothing else, so the archimedean
conditions are independent of it and have to be supplied separately. -/
theorem residue_eq_one_iff {𝔪 : Modulus K} (x : primeToSubgroup 𝔪) :
    residue 𝔪 x = 1 ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      v.valuation K (((x : Kˣ) : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) := by
  simp only [Modulus.exponent_def]
  exact 𝔪.finitePart.sIntegerToQuotient_eq_one_iff 𝔪.finitePart_ne_bot
      ⟨((x : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp x.property v (by simpa using hv)).le⟩

/-- **An element reducing to one and positive at the real places of `𝔪` is congruent to one.** -/
theorem isCongrOne_of_residue_eq_one {𝔪 : Modulus K} {x : Kˣ} (hx : x ∈ primeToSubgroup 𝔪)
    (hres : residue 𝔪 ⟨x, hx⟩ = 1)
    (hpos : ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K)) :
    IsCongrOne 𝔪 x :=
  isCongrOne_iff.mpr ⟨(residue_eq_one_iff ⟨x, hx⟩).mp hres, hpos⟩


/-- **An element congruent to one modulo `𝔪` reduces to one**: the congruence subgroup lies in the
kernel of `residueHom 𝔪`. -/
theorem residueHom_eq_one_of_mem_congruenceSubgroup {𝔪 : Modulus K} {x : primeToSubgroup 𝔪}
    (hx : (x : Kˣ) ∈ congruenceSubgroup 𝔪) : residueHom 𝔪 x = 1 := by
  refine Units.ext ?_
  rw [coe_residueHom, Units.val_one]
  exact (residue_eq_one_iff x).mpr fun v hv ↦
    (mem_congruenceSubgroup.mp hx).valuation_sub_one_le hv


/-- **An element congruent to one is a quotient of integers congruent to one, with a nonzero
totally positive denominator.** If `IsCongrOne 𝔪 x`, then `x = a / b` with `a b : 𝓞 K` both
congruent to one modulo `𝔪.finitePart` and `b` nonzero and totally positive. In particular `a` is
nonzero and has the sign of `x` at every real place. -/
theorem IsCongrOne.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul
    {𝔪 : Modulus K} {x : Kˣ} (hx : IsCongrOne 𝔪 x) :
    ∃ a b : 𝓞 K, a - 1 ∈ 𝔪.finitePart ∧ b - 1 ∈ 𝔪.finitePart ∧ b ≠ 0 ∧
      IsTotallyPositive (b : K) ∧ algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K b * (x : K) := by
  have hxp : x ∈ primeToSubgroup 𝔪 :=
    congruenceSubgroup_le_primeToSubgroup _ (mem_congruenceSubgroup.mpr hx)
  obtain ⟨a, b, hb, hab⟩ :=
    𝔪.finitePart.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
      (fun v hv ↦ (mem_primeToSubgroup.mp hxp v hv).le)
  -- the reduction of `x` modulo the finite part is that of `a`, and is one
  have ha : a - 1 ∈ 𝔪.finitePart := by
    refine Ideal.Quotient.eq.mp ?_
    rw [map_one, ← residue_eq ⟨x, hxp⟩ hb hab, ← coe_residueHom,
      residueHom_eq_one_of_mem_congruenceSubgroup (mem_congruenceSubgroup.mpr hx), Units.val_one]
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (x : K)
  have hq0 : algebraMap (𝓞 K) K q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hq)
  have hH : 𝔪.finitePart * Ideal.span {q} ≠ ⊥ := mul_ne_zero 𝔪.finitePart_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (nonZeroDivisors.ne_zero hq))
  -- Moving `b` inside `𝔪.finitePart * (q)` keeps it a denominator of `x` congruent to one, and
  -- makes it nonzero and totally positive.
  obtain ⟨c, hc0, hcb, hcpos⟩ := exists_isTotallyPositive_sub_mem hH b
  obtain ⟨f, hf, hfq⟩ := Ideal.mem_mul_span_singleton.mp hcb
  refine ⟨a + f * p, c, ?_, ?_, hc0, hcpos, ?_⟩
  · rw [add_sub_right_comm]
    exact 𝔪.finitePart.add_mem ha (𝔪.finitePart.mul_mem_right p hf)
  · rw [← sub_add_sub_cancel c b 1]
    exact 𝔪.finitePart.add_mem (Ideal.mul_le_left hcb) hb
  · have hqx : algebraMap (𝓞 K) K q * (x : K) = algebraMap (𝓞 K) K p := by
      rw [← hpq]
      field_simp
    rw [← sub_add_cancel c b, ← hfq]
    simp only [map_add, map_mul]
    linear_combination hab - algebraMap (𝓞 K) K f * hqx

/-! ### Surjectivity of the reduction -/

/-- **Every residue unit modulo the finite part is the reduction of a field unit prime to it.**
This is what makes the residue-unit factor of the ray class number formula the *whole* of
`(𝓞 K ⧸ 𝔪.finitePart)ˣ` rather than the image of the algebraic integers prime to `𝔪`. -/
theorem residueHom_surjective (𝔪 : Modulus K) : Function.Surjective (residueHom 𝔪) := by
  intro u
  obtain ⟨z, hz⟩ := 𝔪.finitePart.units_map_sIntegerToQuotient_surjective
    (K := K) u
  let e := Set.unitEquivUnitsInteger
    ({v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔪.finitePart}ᶜ) K
  let y := e.symm z
  have hy : (y : Kˣ) ∈ primeToSubgroup 𝔪 := mem_primeToSubgroup.mpr fun v hv ↦
    Set.unit_valuation_eq_one _ K y (by simpa using hv)
  refine ⟨⟨y, hy⟩, Units.ext ?_⟩
  rw [coe_residueHom]
  calc
    residue 𝔪 ⟨y, hy⟩ = 𝔪.finitePart.sIntegerToQuotient (e y).val := by
      apply congrArg (𝔪.finitePart.sIntegerToQuotient (K := K))
      exact Subtype.ext (Set.val_unitEquivUnitsInteger_apply_coe _ K y).symm
    _ = 𝔪.finitePart.sIntegerToQuotient z.val :=
      congrArg (fun t ↦ 𝔪.finitePart.sIntegerToQuotient t.val) (e.apply_symm_apply z)
    _ = u.val := congrArg Units.val hz

/-! ### Transition maps for residue units -/







end TauCeti.GlobalNumberFields
