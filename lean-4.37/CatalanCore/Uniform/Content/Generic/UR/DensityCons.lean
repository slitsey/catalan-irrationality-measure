module

public import CatalanCore.Uniform.Content.Generic.UR.DensityClosure
public import CatalanCore.Uniform.Content.Generic.UR.Rungs

@[expose] public section

/-!
# Density, rung consistency of the closed counts (C01 step 9)

For every list `l` of rungs (so for the rung list of every row of the table: `lin`, `lin2`, `lin4`, `replicate 0`,
the capped lists, the `∞` slots) the closed sum is the sum of the counts below: with all rungs `≥ lo`,
`rsum l v = v · rcnt l v − Σ_{lo ≤ w < v} rcnt l w`, and `rsum l v = 0` for `v < lo`.  Hence a cell model whose
`n_i, s_i` are `rcnt, rsum` of lists with rungs `≥ vlo` satisfies `CellModel.Cons`, the hypothesis of
`ladF_closure_bound` (hbd at the structural breakpoints and piece ends), for every row at once.
-/

set_option autoImplicit false

open Finset

namespace CatalanCore.Uniform.Content.Generic.UR

lemma single_rung_cons (a lo v : ℤ) (ha : lo ≤ a) :
    (if a ≤ v then a else 0) =
      v * (if a ≤ v then (1 : ℤ) else 0) - ∑ w ∈ Ico lo v, (if a ≤ w then (1 : ℤ) else 0) := by
  by_cases h : a ≤ v
  · have hs : ∑ w ∈ Ico lo v, (if a ≤ w then (1 : ℤ) else 0) = v - a := by
      rw [Finset.sum_boole]
      have : (Ico lo v).filter (fun w => a ≤ w) = Ico a v := by
        ext w; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [this, Int.card_Ico]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
    rw [hs]; simp only [if_pos h]; ring
  · have hs : ∑ w ∈ Ico lo v, (if a ≤ w then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have := (Finset.mem_Ico.mp hw).2
      rw [if_neg (by omega)]
    rw [hs]; simp only [if_neg h]; ring

/-- **The closed sum is the sum of the closed counts below.** -/
theorem rsum_cons (l : List ℤ) (lo : ℤ) (hl : ∀ a ∈ l, lo ≤ a) (v : ℤ) :
    rsum l v = v * (rcnt l v : ℤ) - ∑ w ∈ Ico lo v, (rcnt l w : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    have ha := hl a (List.mem_cons_self)
    have e1 : rsum (a :: l) v = rsum [a] v + rsum l v := rsum_append [a] l v
    have e2 : ∀ w, rcnt (a :: l) w = rcnt [a] w + rcnt l w := fun w => rcnt_append [a] l w
    rw [e1, ih', rsum_singleton]
    simp only [e2, rcnt_singleton]
    push_cast
    rw [Finset.sum_add_distrib]
    have := single_rung_cons a lo v ha
    split_ifs at this ⊢ <;> linarith

theorem rsum_below (l : List ℤ) (lo : ℤ) (hl : ∀ a ∈ l, lo ≤ a) {v : ℤ} (hv : v < lo) : rsum l v = 0 := by
  rw [rsum_cons l lo hl v, Finset.Ico_eq_empty (by omega)]
  have : rcnt l v = 0 := by
    unfold rcnt
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro a ha
    have := hl a ha
    simp only [decide_eq_true_eq]; omega
  simp [this]

namespace CellModel

variable {ι : Type} [Fintype ι] (M : CellModel ι)

/-- A cell model whose counts and sums are `rcnt`, `rsum` of lists with rungs `≥ vlo` is rung-consistent. -/
theorem cons_of_lists (l : ι → List ℤ) (hl : ∀ i, ∀ a ∈ l i, M.vlo ≤ a)
    (hn : ∀ i v, M.n i v = rcnt (l i) v) (hs : ∀ i v, M.s i v = rsum (l i) v) : M.Cons :=
  ⟨fun i v hv => by rw [hs]; exact rsum_below _ _ (hl i) hv,
   fun i v => by rw [hs]; simp only [hn]; exact rsum_cons _ _ (hl i) v⟩

end CellModel

end CatalanCore.Uniform.Content.Generic.UR
