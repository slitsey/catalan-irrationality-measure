/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup
import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Norm.AbsNorm

set_option autoImplicit true

public section

open NumberField Ideal
open scoped NumberField nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]



end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

section HeightOne

variable {p : ℕ} [hp : Fact p.Prime]

open IsDedekindDomain





end HeightOne



/-- At most `[K : ℚ]` primes of `𝓞 K` lie over a given nonzero prime of `ℤ`, since each
contributes a positive `ramificationIdx * inertiaDeg` to the fundamental identity. -/
theorem card_primesOverFinset_le_finrank {p : Ideal ℤ} [p.IsMaximal] :
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card ≤ Module.finrank ℚ K := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹p.IsMaximal› Int.not_isField
  calc
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card = ∑ _q : p.primesOver (𝓞 K), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset]
    _ ≤ ∑ q : p.primesOver (𝓞 K), q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ => Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Ideal.ramificationIdx_pos ℤ q.val).ne'
          (Ideal.inertiaDeg_pos q.val ℤ).ne')
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
    _ = Module.finrank ℚ K := _root_.NumberField.RingOfIntegers.rank K







end TauCeti.NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]



end NumberField
