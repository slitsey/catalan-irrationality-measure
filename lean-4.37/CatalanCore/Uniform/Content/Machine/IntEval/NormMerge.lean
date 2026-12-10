module

public import CatalanCore.Uniform.Content.BankShared.Check.StructuralSort
public import CatalanCore.Uniform.Content.Generic.UR.ClosedExpr
public import Mathlib.Tactic.LinearCombination

/-! # Fast ClosedExpr normalisation, N0: sort, then merge neighbours

Generic, structural, kernel-form.  A keyed term list is sorted with `sortFuel` (equal to
`mergeSort`, a permutation) and equal neighbours are merged in one `foldr` pass; a coefficient
that sums to zero is dropped.  The merge is eval-preserving whatever the order of the list
(`mergeAdj_sum`), so no sortedness proof is needed: a sorted list only makes the merge complete,
which is a cost property and not a soundness one.

Kernel facts: only `foldr`, `sortFuel` (fuel = length), and the supplied `same`, `cf`, `setc`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

open CatalanCore.Uniform.Content.BankShared.Check

section Merge

variable {α : Type} (same : α → α → Bool) (cf : α → ℚ) (setc : α → ℚ → α)

/-- Put `e` in front of an already merged list, merging with the head if the keys agree. -/
def mergeStep (e : α) : List α → List α
  | [] => if (cf e).num = 0 then [] else [e]
  | h :: t =>
    if same e h then (if (cf e + cf h).num = 0 then t else setc h (cf e + cf h) :: t)
    else (if (cf e).num = 0 then h :: t else e :: h :: t)

/-- One right-to-left pass merging neighbours with equal keys. -/
def mergeAdj (xs : List α) : List α := xs.foldr (mergeStep same cf setc) []

/-- The weighted sum of a list. -/
noncomputable def wsum (cf : α → ℚ) (w : α → ℝ) (xs : List α) : ℝ :=
  (xs.map fun t => (cf t : ℝ) * w t).sum

variable {same cf setc}

theorem mergeStep_wsum (w : α → ℝ)
    (hsame : ∀ e h, same e h = true → w e = w h)
    (hcf : ∀ t x, cf (setc t x) = x) (hw : ∀ t x, w (setc t x) = w t)
    (e : α) (xs : List α) :
    wsum cf w (mergeStep same cf setc e xs) = (cf e : ℝ) * w e + wsum cf w xs := by
  cases xs with
  | nil =>
    simp only [mergeStep]
    split_ifs with h
    · have : cf e = 0 := Rat.num_eq_zero.mp h
      simp [wsum, this]
    · simp [wsum]
  | cons h t =>
    simp only [mergeStep]
    by_cases hs : same e h = true
    · have hwe := hsame e h hs
      rw [if_pos hs]
      split_ifs with hz
      · have hz' : cf e + cf h = 0 := Rat.num_eq_zero.mp hz
        have hz'' : (cf e : ℝ) + (cf h : ℝ) = 0 := by exact_mod_cast hz'
        simp only [wsum, List.map_cons, List.sum_cons]
        rw [hwe]
        linear_combination (-(w h)) * hz''
      · simp only [wsum, List.map_cons, List.sum_cons, hcf, hw, Rat.cast_add]
        rw [hwe]
        ring
    · rw [if_neg hs]
      split_ifs with hz
      · have : cf e = 0 := Rat.num_eq_zero.mp hz
        simp [wsum, this]
      · simp [wsum]

theorem mergeAdj_wsum (w : α → ℝ)
    (hsame : ∀ e h, same e h = true → w e = w h)
    (hcf : ∀ t x, cf (setc t x) = x) (hw : ∀ t x, w (setc t x) = w t) (xs : List α) :
    wsum cf w (mergeAdj same cf setc xs) = wsum cf w xs := by
  induction xs with
  | nil => simp [mergeAdj, wsum]
  | cons e t ih =>
    have h1 : mergeAdj same cf setc (e :: t) =
        mergeStep same cf setc e (mergeAdj same cf setc t) := by
      simp [mergeAdj]
    rw [h1, mergeStep_wsum w hsame hcf hw, ih]
    simp [wsum]

/-- Every output element of the merge is an input element with a changed coefficient. -/
theorem mergeAdj_all (P : α → Prop) (hP : ∀ t x, P t → P (setc t x)) (xs : List α)
    (h : ∀ t ∈ xs, P t) : ∀ t ∈ mergeAdj same cf setc xs, P t := by
  induction xs with
  | nil => simp [mergeAdj]
  | cons e t ih =>
    have h1 : mergeAdj same cf setc (e :: t) =
        mergeStep same cf setc e (mergeAdj same cf setc t) := by
      simp [mergeAdj]
    rw [h1]
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have he : P e := h e List.mem_cons_self
    cases hm : mergeAdj same cf setc t with
    | nil =>
      rw [hm] at ht
      intro s hs
      simp only [mergeStep] at hs
      split_ifs at hs
      · simp at hs
      · simp only [List.mem_singleton] at hs
        subst hs; exact he
    | cons g r =>
      rw [hm] at ht
      intro s hs
      simp only [mergeStep] at hs
      by_cases hsm : same e g = true
      · rw [if_pos hsm] at hs
        split_ifs at hs
        · exact ht s (List.mem_cons_of_mem _ hs)
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact hP _ _ (ht g List.mem_cons_self)
          · exact ht s (List.mem_cons_of_mem _ hs)
      · rw [if_neg hsm] at hs
        split_ifs at hs
        · exact ht s hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact he
          · exact ht s hs

end Merge

/-- Sort with the structural sort, fuel = length. -/
def sortBy {α : Type} (le : α → α → Bool) (xs : List α) : List α := sortFuel le xs.length xs

theorem sortBy_perm {α : Type} (le : α → α → Bool) (xs : List α) : (sortBy le xs).Perm xs := by
  unfold sortBy
  rw [sortFuel_eq_mergeSort le xs.length xs le_rfl]
  exact List.mergeSort_perm xs le

theorem wsum_perm {α : Type} (cf : α → ℚ) (w : α → ℝ) {xs ys : List α} (h : xs.Perm ys) :
    wsum cf w xs = wsum cf w ys := by
  unfold wsum
  exact (h.map _).sum_eq

/-- Merge neighbours, sort, merge neighbours.  The first pass is linear and needs no order: raw
integration output cancels in adjacent pairs, so it shrinks the list before the sort (G239: 4,642
raw psi atoms to 1,193, against 1,192 keys at the end). -/
def sortMerge {α : Type} (le same : α → α → Bool) (cf : α → ℚ) (setc : α → ℚ → α)
    (xs : List α) : List α :=
  mergeAdj same cf setc (sortBy le (mergeAdj same cf setc xs))

theorem sortMerge_wsum {α : Type} {le same : α → α → Bool} {cf : α → ℚ} {setc : α → ℚ → α}
    (w : α → ℝ) (hsame : ∀ e h, same e h = true → w e = w h)
    (hcf : ∀ t x, cf (setc t x) = x) (hw : ∀ t x, w (setc t x) = w t) (xs : List α) :
    wsum cf w (sortMerge le same cf setc xs) = wsum cf w xs := by
  unfold sortMerge
  rw [mergeAdj_wsum w hsame hcf hw, wsum_perm cf w (sortBy_perm le _),
    mergeAdj_wsum w hsame hcf hw]

theorem sortMerge_all {α : Type} {le same : α → α → Bool} {cf : α → ℚ} {setc : α → ℚ → α}
    (P : α → Prop) (hP : ∀ t x, P t → P (setc t x)) (xs : List α)
    (h : ∀ t ∈ xs, P t) : ∀ t ∈ sortMerge le same cf setc xs, P t := by
  unfold sortMerge
  exact mergeAdj_all P hP _ (fun t ht =>
    mergeAdj_all P hP xs h t ((sortBy_perm le _).mem_iff.mp ht))

#print axioms sortMerge_wsum
#print axioms sortMerge_all

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm
