/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Elementary facts about permutations

`TauCeti.sum_sign_smul_eq_zero_of_mul_swap` cancels a signed sum invariant under a fixed
transposition, for arbitrary additive commutative groups.

This file records general-purpose facts about permutations: a map intertwining two permutations
intertwines their integer powers (`Function.Semiconj.perm_zpow_right`), a transposition
preserves the complement of a set containing neither of its swapped points, an identity between
transpositions,
a permutation transporting two points outside a fixed set to another such pair,
the values of the three-cycle written as a product of two transpositions sharing a point,
a characterization of permutations with a unique fixed point, functions constant on a permutation
orbit, the orbit relation of an involution, a positive-power representative of a relation inside a
periodic orbit, a function whose difference `z ↦ c (σ⁻¹ z) - c z` joins points in the same orbit
(`Equiv.Perm.SameCycle.exists_comp_symm_sub_eq`, `Equiv.Perm.exists_comp_symm_sub_eq_sum`), a
transposition of the only two points of a type forming one cycle on each fibre over a
subsingleton, a permutation transported along an injection, the combination of two
permutations transported along injections with disjoint ranges, a fiber-preserving permutation
carrying one finite family to another with the same equality pattern
(`TauCeti.exists_perm_apply_eq_of_eq_iff`), the fact that a permutation
is a single cycle on each of its own orbits, the transport of its cycles along an equivalence of
types, transport of cycle quotients along conjugating equivalences, and the factorization of an
invariant function through a map on whose fibres the permutation is a single cycle, also stated
for the difference `x ↦ c (σ⁻¹ x) - c x` (`Equiv.Perm.forall_comp_symm_sub_eq_zero_iff`), and a
correction by a power of a cycle for a permutation commuting with it. The set of points on the
cycle through `x` has `Function.minimalPeriod σ x` elements, counted by `Set.ncard`
(`Equiv.Perm.ncard_setOf_sameCycle`, and `Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle`
for a single cycle through every point). Points over distinct classes of the cycle quotient are
distinct (`Equiv.Perm.ne_of_sameCycle_out`), every such class is nonempty
(`Equiv.Perm.card_sameCycle_out_pos`), and precomposing with `σ` does not change a sum over a
`σ`-orbit (`Equiv.Perm.sum_filter_sameCycle_comp`). It also identifies functions invariant under a
permutation with functions on its cycle quotient (`TauCeti.invariantColouringEquiv`). Finally, right
multiplication by `a` is a single cycle on the whole group exactly when `a` generates it
(`Equiv.isCycleOn_mulRight_univ_iff`). Alternating a signed sum over permutations a second time,
along a sign-preserving map of permutation groups, multiplies it by the number of permutations
alternated over (`TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul`), and a signed sum over the
permutations of `Fin (n + 1)` evaluated on a tuple `Fin.cons x w` expands along the slot that
receives `x` (`TauCeti.sum_sign_smul_cons_comp_eq_sum_insertNth`), or along the entry moved to the
front or to any other slot (`TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth`,
`TauCeti.sum_sign_smul_comp_eq_sum_insertNth_removeNth`). Removing a pair `{a, σ a}` from an
involution `σ` by left multiplication with `Equiv.swap a (σ a)` leaves an involution that agrees
with `σ` off the pair (`Function.Involutive.swap_mul`,
`Function.Involutive.swap_mul_apply_eq_self_or`), and multiplying back on the right recovers `σ`
(`Function.Involutive.swap_mul_mul_swap`). An involutive permutation of an infinite type has
infinitely many cycles (`Equiv.Perm.infinite_quotient_sameCycle_of_involutive`). A permutation of a
finite type sends as many points into a set as out of it
(`Equiv.Perm.card_filter_not_and_apply_eq`), the total decrease of a natural-number valued
function along it equals the total increase (`Equiv.Perm.sum_tsub_comp_eq_sum_comp_tsub`), and a
permutation fixing every point except possibly one is the identity
(`Equiv.Perm.eq_one_of_forall_ne_apply_eq_self`).
-/

public section

namespace Function.Semiconj

variable {α γ : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm γ} {g : α → γ}

end Function.Semiconj

namespace Equiv.Perm.SameCycle

variable {α : Type*} {β : Sort*} {σ : Equiv.Perm α} {x y : α} {f : α → β}

variable {γ : Type*} {τ : Equiv.Perm γ} {g : α → γ}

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

/-- A signed permutation sum vanishes if its summand is invariant under a fixed transposition.
This pairs each ordering with its translate by that odd involution. -/
theorem sum_sign_smul_eq_zero_of_mul_swap {M : Type*} [AddCommGroup M]
    (F : Perm α → M) (i j : α) (hij : i ≠ j)
    (hF : ∀ σ, F (σ * swap i j) = F σ) : ∑ σ : Perm α, σ.sign • F σ = 0 := by
  refine Finset.sum_involution (fun σ _ ↦ σ * swap i j) (fun σ _ ↦ ?_)
    (fun σ _ _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by simp [mul_assoc])
  · rw [hF, Perm.sign_mul, Perm.sign_swap hij]
    simp [Units.smul_def]
  · rw [Ne, mul_eq_left, swap_eq_one_iff]
    exact hij

end TauCeti

/-! ### Removing a transposition from an involution -/

namespace Function.Involutive

open Equiv (Perm)

variable {α : Type*} [DecidableEq α] {σ : Perm α}

end Function.Involutive
