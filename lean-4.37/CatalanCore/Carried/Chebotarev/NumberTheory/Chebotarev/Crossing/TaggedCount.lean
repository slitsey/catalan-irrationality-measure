/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Basic.Real.Basic
public import CatalanCore.Carried.Chebotarev.GroupTheory.SpecificGroups.Cyclic.OrderCount
import Mathlib.Data.Rat.Cast.Lemmas

set_option autoImplicit true

public section

open scoped BigOperators

namespace TauCeti.NumberField.Chebotarev

open Finset Nat

/-- The elements of a finite group whose order is divisible by `f`.

The carrier is deliberately a `Finset`, so the tags can be indexed by their order. -/
noncomputable def taggedElements {H : Type*} [Group H] [Fintype H] (f : ℕ) : Finset H :=
  Finset.univ.filter fun τ ↦ f ∣ orderOf τ

/-- Membership in `taggedElements`, unfolded to the order divisibility condition. -/
@[simp]
theorem mem_taggedElements_iff {H : Type*} [Group H] [Fintype H] {f : ℕ} {τ : H} :
    τ ∈ taggedElements f ↔ f ∣ orderOf τ := by
  simp [taggedElements]





/-- **The tagged elements of a cyclic group make up at least a fixed proportion of it.**  When
`f ^ r` divides the order of `H`, at least `(1 - 2 ^ (-r)) ^ #f.primeFactors` of the elements of
`H` have order divisible by `f`.  The exact proportion is `card_taggedElements_cyclic`.

This restates `IsCyclic.le_card_filter_dvd_orderOf` for the `taggedElements` carrier and over
`ℝ`, which is where the density statements consuming it live.  No positivity hypothesis on `f` is
needed: `f ^ r` divides `Nat.card H`, which is nonzero, so `f` is nonzero already. -/
theorem le_card_taggedElements_cyclic {H : Type*} [Group H] [Fintype H] [IsCyclic H] (f r : ℕ)
    (hrpos : 0 < r) (hf : f ^ r ∣ Nat.card H) :
    (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ f.primeFactors.card * (Nat.card H : ℝ) ≤
      ((taggedElements (H := H) f).card : ℝ) := by
  unfold taggedElements
  rw [Nat.card_eq_fintype_card] at hf ⊢
  have hR := (Rat.cast_le (K := ℝ)).mpr (IsCyclic.le_card_filter_dvd_orderOf hrpos hf)
  push_cast at hR
  rwa [← inv_zpow', zpow_natCast]

end TauCeti.NumberField.Chebotarev
