module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Theorem T, the common refinement of the tail pieces (C44, tail agent)

`exists_partition`: a finite set `G ⊆ [0, 1]` of rationals containing `0` and `1` is the set of values
of a strictly increasing sequence `g 0 = 0 < g 1 < … < g n = 1`; no element of `G` lies strictly between
consecutive terms (`partition_gap`).  This is the sorted list of the structural breakpoints of
`t = {u}` and of the decision roots at the base indices.
-/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

theorem exists_partition (G : Finset ℚ) (h0 : (0 : ℚ) ∈ G) (h1 : (1 : ℚ) ∈ G)
    (hsub : ∀ y ∈ G, 0 ≤ y ∧ y ≤ 1) :
    ∃ (n : ℕ) (g : ℕ → ℚ), 0 < n ∧ g 0 = 0 ∧ g n = 1 ∧ (∀ j < n, g j < g (j + 1)) ∧
      (∀ y ∈ G, ∃ j ≤ n, g j = y) := by
  have hcard : 2 ≤ G.card := by
    have : ({0, 1} : Finset ℚ) ⊆ G := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.card_le_card this
    have : ({0, 1} : Finset ℚ).card = 2 := by
      rw [Finset.card_pair (by norm_num)]
    omega
  set N := G.card with hN
  let e := G.orderEmbOfFin (rfl : G.card = N)
  let g : ℕ → ℚ := fun j => if h : j < N then e ⟨j, h⟩ else 1
  have hgmem : ∀ j (hj : j < N), g j ∈ G := by
    intro j hj
    simp only [g, dif_pos hj]
    exact Finset.orderEmbOfFin_mem _ _ _
  refine ⟨N - 1, g, by omega, ?_, ?_, ?_, ?_⟩
  · have hz : 0 < N := by omega
    simp only [g, dif_pos hz]
    have := Finset.orderEmbOfFin_zero (s := G) (rfl : G.card = N) hz
    rw [this]
    apply le_antisymm
    · exact Finset.min'_le _ _ h0
    · exact (hsub _ (Finset.min'_mem _ _)).1
  · have hz : N - 1 < N := by omega
    simp only [g, dif_pos hz]
    refine (Finset.orderEmbOfFin_last (s := G) (rfl : G.card = N) (by omega)).trans ?_
    apply le_antisymm
    · exact (hsub _ (Finset.max'_mem _ _)).2
    · exact Finset.le_max' _ _ h1
  · intro j hj
    have h1 : j < N := by omega
    have h2 : j + 1 < N := by omega
    simp only [g, dif_pos h1, dif_pos h2]
    exact e.strictMono (by simp [Fin.lt_def])
  · intro y hy
    have hr : y ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨⟨j, hj⟩, rfl⟩ := hr
    exact ⟨j, by omega, by have hjN : j < N := hj; simp only [g, dif_pos hjN]⟩

end CatalanCore.Uniform.Content.Generic.UR
