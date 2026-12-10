/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.RamificationInertia.Basic

set_option autoImplicit true

public section

open Ideal Module

namespace Ideal

/-- **A maximal count of primes above `P` forces `e = f = 1`.** If the number of primes of `S`
lying over a prime `P` of `R` equals the rank of `S` over `R`, then each such prime is unramified
over `P` and has trivial inertia degree. No Galois hypothesis is needed. -/
theorem ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Module.Flat R S] (P : Ideal R) (Q : Ideal S)
    [Q.IsPrime] [Q.LiesOver P] (hsplit : (P.primesOver S).ncard = finrank R S) :
    Q.ramificationIdx R = 1 ∧ Q.inertiaDeg R = 1 := by
  have := Ideal.isPrime_of_liesOver Q P
  have := (Algebra.QuasiFinite.finite_primesOver (S := S) P).fintype
  have h := Ideal.sum_ramification_inertia_eq_finrank (S := S) P
  rw [← hsplit, Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_eq_sum_ones] at h
  -- the fundamental identity writes the rank as `∑ e * f` over the primes above `P`; each
  -- summand is at least `1`, and their number already accounts for the whole rank
  exact mul_eq_one.mp ((Finset.sum_eq_sum_iff_of_le fun q _ ↦
    Nat.one_le_of_lt (Nat.mul_pos (ramificationIdx_pos R q.val) (inertiaDeg_pos q.val R))).mp h.symm
    ⟨Q, ‹_›, ‹_›⟩ (Finset.mem_univ _)).symm




end Ideal
