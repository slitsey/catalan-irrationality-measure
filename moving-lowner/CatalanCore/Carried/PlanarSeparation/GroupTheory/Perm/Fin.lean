/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import CatalanCore.Carried.PlanarSeparation.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin
-- Non-public: a cycle and an adjacent transposition generate the permutation group.
import Mathlib.GroupTheory.Perm.Closure

/-!
# Permutations of `Fin n`

This file supplements Mathlib's `Mathlib.GroupTheory.Perm.Fin`.

## Main results

* `Fin.coe_cycleRange`: the value of the cycle `Fin.cycleRange i = (0 1 ⋯ i)` at `j`, as a
  natural number, read off the comparison of the values of `j` and `i`. Unlike
  `Fin.cycleRange_apply` it needs no `NeZero n` instance, and both its case split and its result
  are stated on natural numbers, ready for `omega`.
* `List.formPerm_finRange`, `Fin.formPerm_sort_univ`: the cycle through the points of `Fin n` in
  increasing order is the rotation `finRotate n`, that is `i ↦ i + 1` modulo `n`.
* `Fin.swap_apply_lt_swap_apply`: an adjacent transposition `(a a+1)` of `Fin n` keeps every
  strict pair in order except `a < a + 1` itself.
* `Fin.cons_comp_perm`: prepending a fixed first entry commutes with permuting the other entries,
  through the permutation `Equiv.Perm.decomposeFin.symm (0, σ)` of `Fin (n + 1)` fixing `0`.
* `TauCeti.isCycleOn_finRotate`: the rotation `finRotate n` is a single cycle on all of `Fin n`.
* `TauCeti.closure_finRotate_swap_eq_top`: the rotation `finRotate n` and the transposition `(0 1)`
  generate the permutations of `Fin n`.
* `Equiv.Perm.eq_one_of_rows`: a permutation of `Fin (m * n)` that fixes every point of each
  row `finProdFinEquiv (i, ·)` is the identity. Checking one row at a time keeps each
  `decide +kernel` certificate small.
* `Equiv.Perm.sum_comp_symm_apply_zero`: summing a function of `σ⁻¹ 0` over all permutations of
  `Fin (n + 1)` counts each value `n!` times.
* `Equiv.Perm.consFin`, `Equiv.Perm.snocFin`: ordered insertion and its sign in every
  dimension, including the empty tail missing from the primed Mathlib decomposition.
* `TauCeti.sum_sign_smul_eq_sum_consFin`: reindex a signed permutation sum through ordered
  first-coordinate insertion, including dimension zero.
* `Equiv.Perm.card_filter_val_lt`: a permutation of `Fin n` maps `min n m` indices below `m`.
-/

public section

namespace Fin

end Fin

namespace TauCeti

end TauCeti

namespace Equiv.Perm

section

open _root_.Finset

end

end Equiv.Perm

noncomputable section

namespace Equiv.Perm


/-- Ordered first-coordinate insertion, extending Mathlib's primed decomposition to the
empty tail. The positive-dimensional cases are exactly `decomposeFin'Symm`. -/
def consFin : {n : ℕ} → Fin (n + 1) → Perm (Fin n) → Perm (Fin (n + 1))
  | 0, _, _ => 1
  | _ + 1, j, π => decomposeFin'Symm j π

/-- Positive-dimensional ordered insertion is the native Mathlib construction. -/
lemma consFin_eq_decomposeFin'Symm {n : ℕ} (j : Fin (n + 2)) (π : Perm (Fin (n + 1))) :
    consFin j π = decomposeFin'Symm j π := by
  rfl

/-- Ordered insertion has the native coordinate insertion sign, including the empty tail. -/
@[simp]
lemma sign_consFin {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    (consFin j π).sign = (-1) ^ (j : ℕ) * π.sign := by
  cases n with
  | zero =>
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hπ : π = 1 := Subsingleton.elim _ _
    subst j
    subst π
    simp [consFin]
  | succ n => exact sign_decomposeFin'Symm j π

/-- Every permutation is uniquely an ordered insertion. For a nonempty tail this is the
inverse of Mathlib's `decomposeFin'`; the empty-tail case is the unique map. -/
def consFinEquiv : (n : ℕ) → Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))
  | 0 => Equiv.ofBijective (fun p : Fin 1 × Perm (Fin 0) ↦
      (consFin p.1 p.2 : Perm (Fin 1)))
      (Function.bijective_of_subsingleton' (α := Fin 1 × Perm (Fin 0))
        (β := Perm (Fin 1)) _)
  | _ + 1 => decomposeFin'.symm

/-- The first-coordinate equivalence evaluates to ordered insertion. -/
@[simp]
lemma consFinEquiv_apply {n : ℕ} (j : Fin (n + 1)) (π : Perm (Fin n)) :
    consFinEquiv n (j, π) = consFin j π := by
  cases n with
  | zero => exact Subsingleton.elim (α := Perm (Fin 1)) _ _
  | succ n => exact decomposeFin'_symm j π

end Equiv.Perm

end

namespace TauCeti

open Equiv

/-- Reindex a signed permutation sum by the first coordinate and the remaining ordering.
This is the common decomposition step in simplex and cube boundary formulas. -/
theorem sum_sign_smul_eq_sum_consFin {A : Type*} [AddCommGroup A] (n : ℕ)
    (F : Perm (Fin (n + 1)) → A) :
    ∑ π : Perm (Fin (n + 1)), π.sign • F π =
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ π : Perm (Fin n), π.sign • F (Perm.consFin j π) := by
  rw [← (Perm.consFinEquiv n).sum_comp, Fintype.sum_prod_type]
  simp only [Perm.consFinEquiv_apply, Perm.sign_consFin, mul_smul, Finset.smul_sum,
    Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end TauCeti
