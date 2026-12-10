/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup
import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Different.Derivative
import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Norm.AbsNorm

set_option autoImplicit true

public section

namespace IsCyclotomicExtension

open NumberField TauCeti in
/-- **The level lies in the different ideal.** For `M / K` an `m`-th cyclotomic extension of
number fields, `m` belongs to the different ideal of `𝓞 M` over `𝓞 K`; equivalently that different
divides `(m)`, so only primes dividing `m` can ramify in `M / K`. -/
theorem natCast_mem_differentIdeal (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (m : ℕ) [IsCyclotomicExtension {m} K M] :
    (m : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M) := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · -- At level `0` the claim reads `0 ∈ differentIdeal`, and every ideal contains `0`.
    simp
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) K M
    (Set.mem_singleton m) (NeZero.ne m)
  -- `M = K(ζ)` is generated over `K` by a root `ζ` of `X ^ m - 1`, so `m · 1` lies in the
  -- different.
  simpa using natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := M) (x := hζ.toInteger)
    (a := (1 : 𝓞 K)) (IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := m) hζ)
    (by rw [map_one]; exact hζ.toInteger_isPrimitiveRoot.pow_eq_one)

open NumberField in
/-- In a cyclotomic extension of level `m`, every prime above an ideal not containing `m`
is unramified. -/
theorem isUnramifiedAt_of_natCast_notMem {K : Type*} [Field K] [NumberField K]
    (F : Type*) [Field F] [Algebra K F] (m : ℕ)
    [IsCyclotomicExtension {m} K F] {p : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∉ p)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver p] : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : NumberField F := IsCyclotomicExtension.numberField {m} K F
  by_contra hQ
  refine hm ((Ideal.mem_of_liesOver Q p _).mpr ?_)
  simpa using Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hQ)
    (natCast_mem_differentIdeal K F m)


end IsCyclotomicExtension

namespace IsCyclotomicExtension.Rat

open IsDedekindDomain Ideal NumberField


end IsCyclotomicExtension.Rat

