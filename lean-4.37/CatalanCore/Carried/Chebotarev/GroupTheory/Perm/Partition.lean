/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import CatalanCore.Carried.Chebotarev.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit true

public section

open scoped Finset

namespace Equiv.Perm

open Equiv Equiv.Perm

variable {α β : Type*}

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The cycle lengths of `σ`, including one part for each fixed point.

Unlike `Equiv.Perm.cycleType`, this is a partition of the cardinality of the whole carrier. It
is the permutation-side cycle invariant used to compare a Galois action with factor degrees. -/
def fullCycleType (σ : Equiv.Perm α) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1

/-! ### The two halves of the multiset -/
















end


section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ### Transport along an equivalence of the underlying types -/

/-- The cycle type of a permutation does not change when the underlying type is relabelled.
Mathlib has this for `Equiv.Perm.sign` as `Equiv.Perm.sign_permCongr`, and for the extension of a
permutation to a larger type as `Equiv.Perm.cycleType_extendDomain`; relabelling is the case of
the latter in which the predicate cut out is `True`. -/
@[simp]
theorem cycleType_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  have h : e.permCongr σ =
      σ.extendDomain (e.trans (Equiv.subtypeUnivEquiv (fun _ : β => trivial)).symm) := by
    ext b
    rw [Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, cycleType_extendDomain]

/-- Relabelling the underlying type does not change the number of points that a permutation
moves. -/
@[simp]
theorem card_support_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).support.card = σ.support.card := by
  rw [← sum_cycleType, ← sum_cycleType, cycleType_permCongr]

/-- The parts of `Equiv.Perm.partition` are natural in the underlying type: a relabelling
`e : α ≃ β` leaves them unchanged. This is what lets a statement about the roots of a polynomial,
which form a type with no chosen numbering, be compared with a statement about `Fin n`. -/
@[simp]
theorem parts_partition_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).partition.parts = σ.partition.parts := by
  rw [parts_partition, parts_partition, cycleType_permCongr, card_support_permCongr,
    Fintype.card_congr e]

/-! ### The canonical full cycle type API -/

/-- `fullCycleType` is the unbundled parts of Mathlib's permutation partition. -/
theorem fullCycleType_def (σ : Equiv.Perm α) :
    fullCycleType σ = σ.partition.parts := by
  rw [fullCycleType, parts_partition]

/-! The filter and conjugacy forms of the partition API. -/















/-- Relabelling the carrier does not change a permutation's full cycle type. -/
@[simp]
theorem fullCycleType_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    fullCycleType (e.permCongr σ) = fullCycleType σ := by
  rw [fullCycleType_def, fullCycleType_def, parts_partition_permCongr]


open scoped Classical in
/-- The fibres of `m` meeting the support of `σ` have the sizes of the cycles of `σ`. -/
private theorem map_card_filter_image_eq_cycleType {γ : Type*}
    (σ : Equiv.Perm α) (m : α → γ) (hm : ∀ x y, σ.SameCycle x y ↔ m x = m y) :
    (((Finset.univ.image m).filter fun c => ∃ x ∈ σ.support, m x = c).val.map fun c =>
      (Finset.univ.filter fun x => m x = c).card) = σ.cycleType := by
  set T := Finset.univ.image m
  set R : γ → Prop := fun c => ∃ x ∈ σ.support, m x = c
  rw [cycleType_def, Function.comp_def]
  refine (Multiset.map_eq_map_of_bij_of_nodup _ _ σ.cycleFactorsFinset.nodup
    (T.filter R).nodup
    (fun c hc => m (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.choose)
    ?_ ?_ ?_ ?_).symm
  · intro c hc
    have hx := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      _, mem_cycleFactorsFinset_support_le hc hx, rfl⟩
  · intro c hc d hd hcd
    have hx := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.choose_spec
    have hy := (mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support.choose_spec
    rw [cycle_is_cycleOf hx hc, cycle_is_cycleOf hy hd]
    exact ((hm _ _).mpr hcd).cycleOf_eq
  · intro c hc
    obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.mp hc
    have hmem : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
      cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    refine ⟨_, hmem, ?_⟩
    have hy := (mem_cycleFactorsFinset_iff.mp hmem).1.nonempty_support.choose_spec
    exact ((hm _ _).mp ((mem_support_cycleOf_iff' (mem_support.mp hx)).mp hy)).symm
  · intro c hc
    have hx := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.choose_spec
    set x := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support.choose
    have hxs : σ x ≠ x := mem_support.mp (mem_cycleFactorsFinset_support_le hc hx)
    rw [cycle_is_cycleOf hx hc]
    congr 1
    ext y
    rw [mem_support_cycleOf_iff' hxs, hm]
    simp [eq_comm]

open scoped Classical in
/-- The fibres of `m` missing the support of `σ` are singletons, one for each fixed point. -/
private theorem map_card_filter_image_not_eq_replicate {γ : Type*}
    (σ : Equiv.Perm α) (m : α → γ) (hm : ∀ x y, σ.SameCycle x y ↔ m x = m y) :
    (((Finset.univ.image m).filter fun c => ¬ ∃ x ∈ σ.support, m x = c).val.map fun c =>
      (Finset.univ.filter fun x => m x = c).card) =
      Multiset.replicate (Fintype.card α - σ.support.card) 1 := by
  set T := Finset.univ.image m
  set R : γ → Prop := fun c => ∃ x ∈ σ.support, m x = c
  have himage : T.filter (fun c => ¬ R c) = σ.supportᶜ.image m := by
    ext c
    simp only [T, R, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_compl, not_exists, not_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, fun h => hx x h rfl, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, fun y hy hxy => mem_support.mp hy
        (((hm y x).mpr hxy).apply_eq_self_iff.mpr (notMem_support.mp hx))⟩
  rw [himage, Multiset.eq_replicate]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [Multiset.card_map, Finset.card_val, Finset.card_image_of_injOn, Finset.card_compl]
    intro x hx y _ hxy
    exact ((hm x y).mpr hxy).eq_of_left (notMem_support.mp (Finset.mem_compl.mp hx))
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.card_eq_one.mpr ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hxy => ?_, fun h => h ▸ rfl⟩
    exact (((hm x y).mpr hxy.symm).eq_of_left
      (notMem_support.mp (Finset.mem_compl.mp hx))).symm

open scoped Classical in
/-- If the fibres of `m : α → γ` are the orbits of `σ`, then the full cycle type of `σ` is the
multiset of the sizes of those fibres, one for each value of `m`. -/
theorem fullCycleType_eq_map_card_filter {γ : Type*}
    (σ : Equiv.Perm α) (m : α → γ) (hm : ∀ x y, σ.SameCycle x y ↔ m x = m y) :
    fullCycleType σ =
      (Finset.univ.image m).val.map fun c => (Finset.univ.filter fun x => m x = c).card := by
  rw [fullCycleType, ← map_card_filter_image_eq_cycleType σ m hm,
    ← map_card_filter_image_not_eq_replicate σ m hm, ← Multiset.map_add, Finset.filter_val,
    Finset.filter_val, Multiset.filter_add_not]



end

/-! ### Orbit sizes -/

section OrbitSizes

open MulAction

section

variable (σ : Equiv.Perm α)



end

variable [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)














end OrbitSizes

end Equiv.Perm
