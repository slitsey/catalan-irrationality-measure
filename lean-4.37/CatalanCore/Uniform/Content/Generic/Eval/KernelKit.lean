module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEval
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Dedup

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

open CatalanCore.Uniform.Content.Generic.UR (ClosedExpr)

/-- Insert using a decidable total preorder given as a Boolean comparison. -/
def kernelInsertWith {α : Type*} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: kernelInsertWith le a bs

/-- Stable structural insertion sort with an explicit Boolean comparison. -/
def kernelSortWith {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: xs => kernelInsertWith le a (kernelSortWith le xs)

private theorem kernelInsertWith_split {α : Type*} (le : α → α → Bool) (a : α)
    (before after : List α)
    (hbefore : ∀ b ∈ before, !le a b)
    (hafter : ∀ b ∈ after, le a b) :
    kernelInsertWith le a (before ++ after) = before ++ a :: after := by
  induction before with
  | nil =>
    cases after with
    | nil => rfl
    | cons b bs => simp [kernelInsertWith, hafter b List.mem_cons_self]
  | cons b bs ih =>
    have hb : ¬ le a b = true := by simpa using hbefore b List.mem_cons_self
    change kernelInsertWith le a (b :: (bs ++ after)) = b :: (bs ++ a :: after)
    rw [kernelInsertWith, if_neg hb]
    exact congrArg (b :: ·) (ih (fun c hc ↦ hbefore c (List.mem_cons_of_mem _ hc)))

theorem kernelSortWith_eq_mergeSort {α : Type*} (le : α → α → Bool)
    (ht : ∀ a b c, le a b → le b c → le a c)
    (htot : ∀ a b, le a b || le b a) (xs : List α) :
    kernelSortWith le xs = xs.mergeSort le := by
  induction xs with
  | nil => simp [kernelSortWith]
  | cons a xs ih =>
    obtain ⟨before, after, hfull, htail, hbefore⟩ := List.mergeSort_cons ht htot a xs
    have hs := List.pairwise_mergeSort ht htot (a :: xs)
    rw [hfull] at hs
    have hafter (b : α) (hb : b ∈ after) : le a b :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 b hb
    rw [kernelSortWith, ih, hfull, htail]
    exact kernelInsertWith_split le a before after hbefore hafter

/-- Stable structural insertion sort using a rational key and integer cross-products. -/
def kernelSortBy {α : Type*} (key : α → ℚ) (xs : List α) : List α :=
  kernelSortWith (fun a b ↦
    let x := key a
    let y := key b
    decide (x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ))) xs

/-- Stable structural insertion sort on rational walls. -/
def kernelSortRat (xs : List ℚ) : List ℚ := kernelSortBy id xs

theorem kernelSortBy_eq_mergeSort {α : Type*} (key : α → ℚ) (xs : List α) :
    kernelSortBy key xs = xs.mergeSort (fun a b ↦ decide (key a ≤ key b)) := by
  let le (a b : α) := decide (key a ≤ key b)
  have ht (a b c : α) : le a b → le b c → le a c := by
    simpa only [le, decide_eq_true_eq] using
      (show key a ≤ key b → key b ≤ key c → key a ≤ key c from le_trans)
  have htot (a b : α) : le a b || le b a := by
    simpa only [le, Bool.or_eq_true, decide_eq_true_eq] using le_total (key a) (key b)
  unfold kernelSortBy
  rw [show (fun a b ↦
      decide ((key a).num * ((key b).den : ℤ) ≤ (key b).num * ((key a).den : ℤ))) = le by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [le, decide_eq_true_eq, Rat.le_iff]]
  exact kernelSortWith_eq_mergeSort le ht htot xs
theorem kernelSortRat_eq_mergeSort (xs : List ℚ) :
    kernelSortRat xs = xs.mergeSort (fun a b ↦ decide (a ≤ b)) :=
  kernelSortBy_eq_mergeSort id xs

/-- Keep the last occurrence of each value, following Mathlib List.dedup. -/
def kernelDedup {α : Type*} [DecidableEq α] (xs : List α) : List α :=
  xs.foldr (fun a out ↦ if a ∈ out then out else a :: out) []

theorem kernelDedup_eq_dedup {α : Type*} [DecidableEq α] (xs : List α) :
    kernelDedup xs = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if a ∈ kernelDedup xs then kernelDedup xs else a :: kernelDedup xs) = _
    rw [ih, List.dedup_cons']

/-- Check that the certified interval lies inside the supplied decimal or rational bounds. -/
def encloseContains (e : ClosedExpr) (k : ℕ) (lo hi : ℤ) (den : ℕ) : Bool :=
  if den = 0 then false else
    let bounds := e.enclose k false
    decide (lo * (bounds.1.den : ℤ) ≤ bounds.1.num * (den : ℤ)) &&
      decide (bounds.2.num * (den : ℤ) ≤ hi * (bounds.2.den : ℤ))

theorem encloseContains_sound (e : ClosedExpr) (he : e.WF) (k : ℕ) (lo hi : ℤ) (den : ℕ)
    (h : encloseContains e k lo hi den = true) :
    (lo : ℝ) / (den : ℝ) ≤ e.eval ∧ e.eval ≤ (hi : ℝ) / (den : ℝ) := by
  unfold encloseContains at h
  split at h
  · contradiction
  · rename_i hden
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hhi⟩ := h
    have hd : (0 : ℝ) < den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
    let q := (e.enclose k false).1
    let r := (e.enclose k false).2
    have hl : (lo : ℝ) / (den : ℝ) ≤ (q : ℝ) := by
      rw [Rat.cast_def]
      apply (div_le_div_iff₀ hd (Nat.cast_pos.mpr q.den_pos)).mpr
      exact_mod_cast hlo
    have hr : (r : ℝ) ≤ (hi : ℝ) / (den : ℝ) := by
      rw [Rat.cast_def]
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr r.den_pos) hd).mpr
      exact_mod_cast hhi
    obtain ⟨el, eh⟩ := e.enclose_sound he k false
    exact ⟨hl.trans el, eh.trans hr⟩

/-- Force the result constructor before comparing its payload to a separate literal. -/
def kernelOptionCheck {α : Type*} [DecidableEq α] (expected : α) : Option α → Bool
  | none => false
  | some actual => decide (actual = expected)

theorem kernelOptionCheck_eq_true {α : Type*} [DecidableEq α] (expected : α) (result : Option α) :
    kernelOptionCheck expected result = true ↔ result = some expected := by
  cases result <;> simp [kernelOptionCheck]

end CatalanCore.Uniform.Content.Generic.Eval
