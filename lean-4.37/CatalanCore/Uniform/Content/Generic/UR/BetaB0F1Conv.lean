module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family

/-! # Beta B0, `f1` rows: the active sets are convex in the fibre index -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0F1_take_mono (π : List (Fin 4)) {a b : Fin 5} (h : a ≤ b) {j : Fin 4}
    (hj : j ∈ π.take a.val) : j ∈ π.take b.val :=
  List.take_subset_take_left π (by exact h) hj

theorem betaB0F1_mem_a (π : List (Fin 4)) (i : Fin 5) :
    BetaModelRow.a ∈ betaActiveAfter π i ↔ 1 ∉ π.take i.val := by
  unfold betaActiveAfter
  by_cases h1 : 1 ∈ π.take i.val <;> by_cases h2 : 2 ∈ π.take i.val <;>
    by_cases h3 : 0 ∈ π.take i.val <;> by_cases h4 : 3 ∈ π.take i.val <;> simp [h1, h2, h3, h4]

theorem betaB0F1_mem_l1 (π : List (Fin 4)) (i : Fin 5) :
    BetaModelRow.l₁ ∈ betaActiveAfter π i ↔ 2 ∉ π.take i.val := by
  unfold betaActiveAfter
  by_cases h1 : 1 ∈ π.take i.val <;> by_cases h2 : 2 ∈ π.take i.val <;>
    by_cases h3 : 0 ∈ π.take i.val <;> by_cases h4 : 3 ∈ π.take i.val <;> simp [h1, h2, h3, h4]

theorem betaB0F1_mem_l2 (π : List (Fin 4)) (i : Fin 5) :
    BetaModelRow.l₂ ∈ betaActiveAfter π i ↔ 2 ∉ π.take i.val := by
  unfold betaActiveAfter
  by_cases h1 : 1 ∈ π.take i.val <;> by_cases h2 : 2 ∈ π.take i.val <;>
    by_cases h3 : 0 ∈ π.take i.val <;> by_cases h4 : 3 ∈ π.take i.val <;> simp [h1, h2, h3, h4]

theorem betaB0F1_mem_b (π : List (Fin 4)) (i : Fin 5) :
    BetaModelRow.b ∈ betaActiveAfter π i ↔ 0 ∈ π.take i.val := by
  unfold betaActiveAfter
  by_cases h1 : 1 ∈ π.take i.val <;> by_cases h2 : 2 ∈ π.take i.val <;>
    by_cases h3 : 0 ∈ π.take i.val <;> by_cases h4 : 3 ∈ π.take i.val <;> simp [h1, h2, h3, h4]

theorem betaB0F1_mem_h1 (π : List (Fin 4)) (i : Fin 5) :
    BetaModelRow.h₁ ∈ betaActiveAfter π i ↔ 3 ∈ π.take i.val := by
  unfold betaActiveAfter
  by_cases h1 : 1 ∈ π.take i.val <;> by_cases h2 : 2 ∈ π.take i.val <;>
    by_cases h3 : 0 ∈ π.take i.val <;> by_cases h4 : 3 ∈ π.take i.val <;> simp [h1, h2, h3, h4]

theorem betaB0F1_mem_h2 (π : List (Fin 4)) (i : Fin 5) :
    BetaModelRow.h₂ ∈ betaActiveAfter π i ↔ 3 ∈ π.take i.val := by
  unfold betaActiveAfter
  by_cases h1 : 1 ∈ π.take i.val <;> by_cases h2 : 2 ∈ π.take i.val <;>
    by_cases h3 : 0 ∈ π.take i.val <;> by_cases h4 : 3 ∈ π.take i.val <;> simp [h1, h2, h3, h4]

/-- Active sets are convex in the fibre index. -/
theorem betaB0F1_act_conv (π : List (Fin 4)) {a b c : Fin 5} (hab : a ≤ b) (hbc : b ≤ c)
    (r : BetaModelRow) (h1 : r ∈ betaActiveAfter π a) (h3 : r ∈ betaActiveAfter π c) :
    r ∈ betaActiveAfter π b := by
  have m1 := fun j (h : j ∈ π.take a.val) => betaB0F1_take_mono π hab h
  have m2 := fun j (h : j ∈ π.take b.val) => betaB0F1_take_mono π hbc h
  cases r
  · rw [betaB0F1_mem_a] at h1 h3 ⊢; exact fun h => h3 (m2 _ h)
  · rw [betaB0F1_mem_l1] at h1 h3 ⊢; exact fun h => h3 (m2 _ h)
  · rw [betaB0F1_mem_l2] at h1 h3 ⊢; exact fun h => h3 (m2 _ h)
  · rw [betaB0F1_mem_b] at h1 h3 ⊢; exact m1 _ h1
  · rw [betaB0F1_mem_h1] at h1 h3 ⊢; exact m1 _ h1
  · rw [betaB0F1_mem_h2] at h1 h3 ⊢; exact m1 _ h1

/-- Free sets are convex in the fibre index. -/
theorem betaB0F1_free_conv (π : List (Fin 4)) {a b c : Fin 5} (hab : a ≤ b) (hbc : b ≤ c)
    (r : BetaModelRow) (h1 : r ∉ betaActiveAfter π a) (h3 : r ∉ betaActiveAfter π c) :
    r ∉ betaActiveAfter π b := by
  have m1 := fun j (h : j ∈ π.take a.val) => betaB0F1_take_mono π hab h
  have m2 := fun j (h : j ∈ π.take b.val) => betaB0F1_take_mono π hbc h
  cases r
  · rw [betaB0F1_mem_a] at h1 h3 ⊢; exact not_not.mpr (m1 _ (not_not.mp h1))
  · rw [betaB0F1_mem_l1] at h1 h3 ⊢; exact not_not.mpr (m1 _ (not_not.mp h1))
  · rw [betaB0F1_mem_l2] at h1 h3 ⊢; exact not_not.mpr (m1 _ (not_not.mp h1))
  · rw [betaB0F1_mem_b] at h1 h3 ⊢; exact fun h => h3 (m2 _ h)
  · rw [betaB0F1_mem_h1] at h1 h3 ⊢; exact fun h => h3 (m2 _ h)
  · rw [betaB0F1_mem_h2] at h1 h3 ⊢; exact fun h => h3 (m2 _ h)

end

end CatalanCore.Uniform.Content.Generic.UR
