module

public import CatalanCore.Uniform.Content.BankShared.Check.StructuralSort

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open BankShared.Check

private def insertWindowRun {α κ : Type} [DecidableEq κ] (key : α → κ) (x : α × ℕ) :
    List (κ × List (α × ℕ)) → List (κ × List (α × ℕ))
  | [] => [(key x.1, [x])]
  | (k, xs) :: runs =>
    if key x.1 = k then (k, x :: xs) :: runs else (key x.1, [x]) :: (k, xs) :: runs

private def windowRuns {α κ : Type} [DecidableEq κ] (key : α → κ)
    (tickets : List (α × ℕ)) : List (κ × List (α × ℕ)) :=
  tickets.foldr (insertWindowRun key) []

/-- Sort only the actual windows, retaining a unique original ordinal on each. -/
def lownerWindowLayout {α κ : Type} [DecidableEq κ] (key : α → κ)
    (le : κ → κ → Bool) (windows : List α) : List (κ × List (α × ℕ)) :=
  windowRuns key (sortFuel (fun x y => le (key x.1) (key y.1)) windows.length windows.zipIdx)

private def applyWindowRuns {α κ β γ : Type} [DecidableEq κ] (attach : α → β → γ) :
    List (κ × List (α × ℕ)) → List (κ × β) → List (γ × ℕ)
  | (k, xs) :: groups, (l, value) :: table =>
    if k = l then
      xs.map (fun x => (attach x.1 value, x.2)) ++ applyWindowRuns attach groups table
    else []
  | _, _ => []

/-- Align runs with the table in key order, then return the observations in window order. -/
def lownerJoinWindowTable {α κ β γ : Type} [DecidableEq κ]
    (attach : α → β → γ) (groups : List (κ × List (α × ℕ))) (table : List (κ × β)) :
    List γ :=
  let tagged := applyWindowRuns attach groups table
  (sortFuel (fun x y => decide (x.2 ≤ y.2)) tagged.length tagged).map Prod.fst

private theorem applyWindowRuns_map {α κ β γ : Type} [DecidableEq κ]
    (attach : α → β → γ) (read : κ → β) (groups : List (κ × List (α × ℕ))) :
    applyWindowRuns attach groups (groups.map fun g => (g.1, read g.1)) =
      groups.flatMap fun (k, xs) => xs.map fun x => (attach x.1 (read k), x.2) := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    rcases group with ⟨k, xs⟩
    simp only [List.map_cons, applyWindowRuns, ite_true, List.flatMap_cons, ih]

private theorem apply_insertWindowRun {α κ β γ : Type} [DecidableEq κ]
    (key : α → κ) (attach : α → β → γ) (read : κ → β)
    (x : α × ℕ) (groups : List (κ × List (α × ℕ))) :
    (insertWindowRun key x groups).flatMap
        (fun (k, xs) => xs.map fun x => (attach x.1 (read k), x.2)) =
      (attach x.1 (read (key x.1)), x.2) ::
        groups.flatMap (fun (k, xs) => xs.map fun x => (attach x.1 (read k), x.2)) := by
  cases groups with
  | nil => rfl
  | cons group groups =>
    rcases group with ⟨k, xs⟩
    by_cases h : key x.1 = k <;> simp [insertWindowRun, h]

private theorem apply_windowRuns {α κ β γ : Type} [DecidableEq κ]
    (key : α → κ) (attach : α → β → γ) (read : κ → β) (tickets : List (α × ℕ)) :
    (windowRuns key tickets).flatMap
        (fun (k, xs) => xs.map fun x => (attach x.1 (read k), x.2)) =
      tickets.map fun x => (attach x.1 (read (key x.1)), x.2) := by
  induction tickets with
  | nil => rfl
  | cons x tickets ih =>
    change (insertWindowRun key x (windowRuns key tickets)).flatMap _ = _
    rw [apply_insertWindowRun, ih, List.map_cons]

private theorem sort_ordinal_eq {α : Type} (items : List α) (tagged : List (α × ℕ))
    (h : tagged.Perm items.zipIdx) :
    sortFuel (fun x y => decide (x.2 ≤ y.2)) tagged.length tagged = items.zipIdx := by
  let le : α × ℕ → α × ℕ → Bool := fun x y => decide (x.2 ≤ y.2)
  change sortFuel le tagged.length tagged = _
  rw [sortFuel_eq_mergeSort le tagged.length tagged (by rfl)]
  have hPerm := (List.mergeSort_perm tagged le).trans h
  have hSorted : (tagged.mergeSort le).Pairwise (fun x y => x.2 ≤ y.2) := by
    have h' := List.pairwise_mergeSort (le := le)
      (fun x y z hxy hyz => by
        simpa [le] using Nat.le_trans (by simpa [le] using hxy) (by simpa [le] using hyz))
      (fun x y => by simpa [le] using Nat.le_total x.2 y.2) tagged
    exact h'.imp (by intro x y hxy; simpa [le] using hxy)
  have hOriginal : items.zipIdx.Pairwise (fun x y => x.2 ≤ y.2) := by
    rw [← List.pairwise_map (f := Prod.snd), List.zipIdx_map_snd]
    exact List.pairwise_le_range'
  refine List.Perm.eq_of_pairwise (le := fun x y : α × ℕ => x.2 ≤ y.2)
    (fun x y hx hy hxy hyx => ?_) hSorted hOriginal hPerm
  have hOrd : x.2 = y.2 := Nat.le_antisymm hxy hyx
  have hFirstX := List.mem_zipIdx_iff_getElem?.mp (hPerm.subset hx)
  have hFirstY := List.mem_zipIdx_iff_getElem?.mp hy
  rw [hOrd, hFirstY] at hFirstX
  exact Prod.ext (Option.some.inj hFirstX.symm) hOrd

/-- Every ticket receives its direct read, preserving the order of all occurrences. -/
theorem lownerJoinWindowTable_eq {α κ β γ : Type} [DecidableEq κ]
    (key : α → κ) (le : κ → κ → Bool) (attach : α → β → γ) (read : κ → β)
    (windows : List α) :
    let layout := lownerWindowLayout key le windows
    lownerJoinWindowTable attach layout (layout.map fun g => (g.1, read g.1)) =
      windows.map (fun w => attach w (read (key w))) := by
  let byKey : α × ℕ → α × ℕ → Bool := fun x y => le (key x.1) (key y.1)
  let direct : α → γ := fun x => attach x (read (key x))
  let tagged := sortFuel byKey windows.length windows.zipIdx
  dsimp only [lownerWindowLayout]
  change lownerJoinWindowTable attach (windowRuns key tagged)
    ((windowRuns key tagged).map fun g => (g.1, read g.1)) = windows.map direct
  rw [lownerJoinWindowTable, applyWindowRuns_map, apply_windowRuns]
  have hLen : windows.zipIdx.length ≤ windows.length := by simp
  have hp : tagged.Perm windows.zipIdx := by
    rw [show tagged = _ from sortFuel_eq_mergeSort byKey windows.length windows.zipIdx hLen]
    exact List.mergeSort_perm _ _
  have hm : (tagged.map fun x => (direct x.1, x.2)).Perm (windows.map direct).zipIdx := by
    rw [List.zipIdx_map]
    exact hp.map (Prod.map direct id)
  change (sortFuel (fun x y => decide (x.2 ≤ y.2)) (tagged.map fun x => (direct x.1, x.2)).length
    (tagged.map fun x => (direct x.1, x.2))).map Prod.fst = windows.map direct
  rw [sort_ordinal_eq (windows.map direct) _ hm, List.zipIdx_map_fst]

#print axioms lownerJoinWindowTable_eq

private def withWindowReads {α κ β γ ρ : Type} (attach : α → β → γ) (read : κ → β)
    (force : β → (β → ρ) → ρ) :
    List (κ × List (α × ℕ)) → (List (γ × ℕ) → ρ) → ρ
  | [], next => next []
  | (k, xs) :: groups, next => force (read k) fun value =>
    withWindowReads attach read force groups fun tail =>
      next (xs.map (fun x => (attach x.1 value, x.2)) ++ tail)

private def withListSpine {α ρ : Type} : List α → (List α → ρ) → ρ
  | [], next => next []
  | x :: xs, next => withListSpine xs (fun ys => next (x :: ys))

private theorem withListSpine_eq {α ρ : Type} (xs : List α) (next : List α → ρ) :
    withListSpine xs next = next xs := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih => exact ih (fun ys => next (x :: ys))

/-- Force one observation per run and one restored list before downstream index scoring. -/
def lownerWithWindowReads {α κ β γ ρ : Type} (attach : α → β → γ) (read : κ → β)
    (force : β → (β → ρ) → ρ) (groups : List (κ × List (α × ℕ))) (next : List γ → ρ) : ρ :=
  withWindowReads attach read force groups fun tagged =>
    withListSpine ((sortFuel (fun x y => decide (x.2 ≤ y.2)) tagged.length tagged).map Prod.fst) next

theorem lownerWithWindowReads_eq_table {α κ β γ ρ : Type} [DecidableEq κ]
    (attach : α → β → γ) (read : κ → β) (force : β → (β → ρ) → ρ)
    (hForce : ∀ value next, force value next = next value)
    (groups : List (κ × List (α × ℕ))) (next : List γ → ρ) :
    lownerWithWindowReads attach read force groups next =
      next (lownerJoinWindowTable attach groups (groups.map fun g => (g.1, read g.1))) := by
  have h (done : List (γ × ℕ) → ρ) :
      withWindowReads attach read force groups done =
        done (groups.flatMap (fun (k, xs) => xs.map fun x => (attach x.1 (read k), x.2))) := by
    induction groups generalizing done with
    | nil => rfl
    | cons group groups ih =>
      rcases group with ⟨k, xs⟩
      simp only [withWindowReads, hForce, List.flatMap_cons, ih]
  simp only [lownerWithWindowReads, lownerJoinWindowTable, applyWindowRuns_map, h, withListSpine_eq]

#print axioms lownerWithWindowReads_eq_table

end CatalanCore.Uniform.Content.Generic.UR
