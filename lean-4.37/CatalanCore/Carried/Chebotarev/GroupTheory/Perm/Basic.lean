/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

set_option autoImplicit true

public section

namespace Function.Semiconj

variable {α γ : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm γ} {g : α → γ}

/-- A map intertwining two permutations also intertwines all of their integer powers. This
extends `Function.Semiconj.iterate_right` to negative exponents. -/
theorem perm_zpow_right (hg : Function.Semiconj g σ τ) (k : ℤ) :
    Function.Semiconj g ⇑(σ ^ k) ⇑(τ ^ k) := by
  intro z
  have hinv : Function.Semiconj g (σ⁻¹ : Equiv.Perm α) (τ⁻¹ : Equiv.Perm γ) :=
    inverses_right hg σ.right_inv τ.left_inv
  cases k with
  | ofNat m =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow] using
        (iterate_right hg m z)
  | negSucc m =>
      simpa only [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow] using
        (iterate_right hinv (m + 1) z)

end Function.Semiconj

namespace Equiv.Perm.SameCycle

variable {α : Type*} {β : Sort*} {σ : Equiv.Perm α} {x y : α} {f : α → β}

variable {γ : Type*} {τ : Equiv.Perm γ} {g : α → γ}



/-- A map intertwining two permutations carries orbits of the first permutation into orbits of
the second. -/
theorem map (hσ : σ.SameCycle x y) (hg : ∀ z, g (σ z) = τ (g z)) :
    τ.SameCycle (g x) (g y) := by
  obtain ⟨k, rfl⟩ := hσ
  exact ⟨k, (Function.Semiconj.perm_zpow_right hg k x).symm⟩




end Equiv.Perm.SameCycle

namespace TauCeti


end TauCeti

namespace Equiv.Perm

variable {α : Type*} (σ : Equiv.Perm α)



















end Equiv.Perm

namespace Equiv


end Equiv

namespace Equiv

section CycleQuotient

open Equiv.Perm






end CycleQuotient

end Equiv

namespace TauCeti

open Equiv Equiv.Perm

variable {α σ : Type*}









variable {α : Type*} [Fintype α] [DecidableEq α]














end TauCeti

/-! ### Removing a transposition from an involution -/

namespace Function.Involutive

open Equiv (Perm)

variable {α : Type*} [DecidableEq α] {σ : Perm α}




end Function.Involutive
