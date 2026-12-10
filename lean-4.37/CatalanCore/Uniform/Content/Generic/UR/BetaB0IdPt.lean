module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdComb

/-! # Beta B0 Id: the pointwise identities in `c = d - |A|`

Each fibre term of a combined atom equals `c + (r - c)_+ + indicator - 4`, from integer arithmetic. -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaId_arithFA (d a x : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] (hx : x + 1 = d)
    (hP : P → x ≤ a) (hQ : Q ↔ P ∧ a ≤ x) :
    ((d - (a + 4) : ℕ) : ℝ) +
      ((if P ∨ min 3 (d - a) = 0 then min 3 (d - a) else min 3 (d - a) - 1 : ℕ) : ℝ) +
      (if a + 4 ≤ d then 1 else 0) - 3 =
    ((d : ℝ) - a) + max (1 - ((d : ℝ) - a)) 0 + (if Q then 1 else 0) - 4 := by
  have key : ((d - (a + 4) : ℕ) : ℤ) +
      ((if P ∨ min 3 (d - a) = 0 then min 3 (d - a) else min 3 (d - a) - 1 : ℕ) : ℤ) +
      (if a + 4 ≤ d then 1 else 0) - 3 =
      ((d : ℤ) - a) + max (1 - ((d : ℤ) - a)) 0 + (if Q then 1 else 0) - 4 := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at hP hQ ⊢ <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (1 - ((d : ℝ) - a)) 0 = (((max (1 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaId_arithFC (d a x : ℕ) (P : Prop) [Decidable P] (hx : x + 2 = d)
    (hP : P → x ≤ a) :
    ((d - (a + 4) : ℕ) : ℝ) +
      ((if P ∨ min 3 (d - a) = 0 then min 3 (d - a) else min 3 (d - a) - 1 : ℕ) : ℝ) +
      (if a + 4 ≤ d then 1 else 0) - 3 =
    ((d : ℝ) - a) + max (1 - ((d : ℝ) - a)) 0 +
      (if P ∧ 1 ≤ (d : ℝ) - a ∧ (d : ℝ) - a ≤ 2 then 1 else 0) - 4 := by
  have c1 : (1 : ℝ) ≤ (d : ℝ) - a ↔ a + 1 ≤ d := by
    rw [le_sub_iff_add_le]; norm_cast; omega
  have c2 : (d : ℝ) - a ≤ 2 ↔ d ≤ a + 2 := by
    rw [sub_le_iff_le_add]; norm_cast; omega
  simp only [c1, c2]
  have key : ((d - (a + 4) : ℕ) : ℤ) +
      ((if P ∨ min 3 (d - a) = 0 then min 3 (d - a) else min 3 (d - a) - 1 : ℕ) : ℤ) +
      (if a + 4 ≤ d then 1 else 0) - 3 =
      ((d : ℤ) - a) + max (1 - ((d : ℤ) - a)) 0 +
        (if P ∧ a + 1 ≤ d ∧ d ≤ a + 2 then 1 else 0) - 4 := by
    by_cases hp : P <;> simp [hp] at hP ⊢ <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (1 - ((d : ℝ) - a)) 0 = (((max (1 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaId_arithDP (d a x : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] (hx : x + 2 = d)
    (hP : P → x ≤ a) (hQ : Q ↔ P ∧ a ≤ x) :
    ((d - (a + 4) : ℕ) : ℝ) +
      ((if P ∨ min 3 (d - (a + 1)) = 0 then min 3 (d - (a + 1)) else min 3 (d - (a + 1)) - 1 : ℕ)
        : ℝ) - 2 =
    ((d : ℝ) - a) + max (2 - ((d : ℝ) - a)) 0 + (if Q then 1 else 0) - 4 := by
  have key : ((d - (a + 4) : ℕ) : ℤ) +
      ((if P ∨ min 3 (d - (a + 1)) = 0 then min 3 (d - (a + 1)) else min 3 (d - (a + 1)) - 1 : ℕ)
        : ℤ) - 2 =
      ((d : ℤ) - a) + max (2 - ((d : ℤ) - a)) 0 + (if Q then 1 else 0) - 4 := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at hP hQ ⊢ <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (2 - ((d : ℝ) - a)) 0 = (((max (2 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaId_arithFB (d a x : ℕ) (P : Prop) [Decidable P] (hx : x + d = 7)
    (hP : P → x + a ≤ 6) :
    ((d - (a + 4) : ℕ) : ℝ) + ((if P ∨ min 3 (d - a) = 3 then 1 else 0 : ℕ) : ℝ) +
      (if a + 4 ≤ d then 1 else 0) - 2 =
    ((d : ℝ) - a) + max (2 - ((d : ℝ) - a)) 0 +
      (if P ∧ 1 ≤ (d : ℝ) - a ∧ (d : ℝ) - a ≤ 2 then 1 else 0) - 4 := by
  have c1 : (1 : ℝ) ≤ (d : ℝ) - a ↔ a + 1 ≤ d := by
    rw [le_sub_iff_add_le]; norm_cast; omega
  have c2 : (d : ℝ) - a ≤ 2 ↔ d ≤ a + 2 := by
    rw [sub_le_iff_le_add]; norm_cast; omega
  simp only [c1, c2]
  have key : ((d - (a + 4) : ℕ) : ℤ) + ((if P ∨ min 3 (d - a) = 3 then 1 else 0 : ℕ) : ℤ) +
      (if a + 4 ≤ d then 1 else 0) - 2 =
      ((d : ℤ) - a) + max (2 - ((d : ℤ) - a)) 0 +
        (if P ∧ a + 1 ≤ d ∧ d ≤ a + 2 then 1 else 0) - 4 := by
    by_cases hp : P <;> simp [hp] at hP ⊢ <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (2 - ((d : ℝ) - a)) 0 = (((max (2 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaId_arithDL (d a x : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] (hx : x + d = 8)
    (hP : P → x + a ≤ 6) (hQ : Q ↔ P ∧ d ≤ a + 2) :
    ((d - (a + 4) : ℕ) : ℝ) + ((if P ∨ min 3 (d - a) = 3 then 1 else 0 : ℕ) : ℝ) +
      (if a + 4 ≤ d then 1 else 0) - 2 =
    ((d : ℝ) - a) + max (2 - ((d : ℝ) - a)) 0 + (if Q then 1 else 0) - 4 := by
  have key : ((d - (a + 4) : ℕ) : ℤ) + ((if P ∨ min 3 (d - a) = 3 then 1 else 0 : ℕ) : ℤ) +
      (if a + 4 ≤ d then 1 else 0) - 2 =
      ((d : ℤ) - a) + max (2 - ((d : ℤ) - a)) 0 + (if Q then 1 else 0) - 4 := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at hP hQ ⊢ <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (2 - ((d : ℝ) - a)) 0 = (((max (2 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

/-! ### Finset glue -/

theorem betaId_cap_true (d : ℕ) (A : Finset BetaModelRow) :
    betaCombPlusCapacity d true A = min 3 (d - A.card) := by
  rw [betaCombPlusCapacity_eq]; simp

theorem betaId_cap_false (d : ℕ) (A : Finset BetaModelRow) :
    betaCombPlusCapacity d false A = min 3 (d - (A.card + 1)) := by
  rw [betaCombPlusCapacity_eq]; simp

theorem betaId_eq_iff (A X : Finset BetaModelRow) : A = X ↔ X ⊆ A ∧ A.card ≤ X.card := by
  constructor
  · rintro rfl; exact ⟨subset_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩; exact (eq_of_subset_of_card_le h1 h2).symm

theorem betaId_ptFA (d : ℕ) (X A : Finset BetaModelRow) (hX : X.card + 1 = d) :
    betaPtPlane1 d X A =
      ((d : ℝ) - A.card) + max (1 - ((d : ℝ) - A.card)) 0 + (if A = X then 1 else 0) - 4 := by
  unfold betaPtPlane1
  simp only [betaId_cap_true]
  exact betaId_arithFA d A.card X.card (X ⊆ A) (A = X) hX (fun h => card_le_card h)
    (betaId_eq_iff A X)

theorem betaId_ptFC (d : ℕ) (X A : Finset BetaModelRow) (hX : X.card + 2 = d) :
    betaPtPlane1 d X A =
      ((d : ℝ) - A.card) + max (1 - ((d : ℝ) - A.card)) 0 +
        (if X ⊆ A ∧ 1 ≤ (d : ℝ) - A.card ∧ (d : ℝ) - A.card ≤ 2 then 1 else 0) - 4 := by
  unfold betaPtPlane1
  simp only [betaId_cap_true]
  exact betaId_arithFC d A.card X.card (X ⊆ A) hX (fun h => card_le_card h)

theorem betaId_ptDP (d : ℕ) (X A : Finset BetaModelRow) (hX : X.card + 2 = d) :
    betaPtPlane0 d X A =
      ((d : ℝ) - A.card) + max (2 - ((d : ℝ) - A.card)) 0 + (if A = X then 1 else 0) - 4 := by
  unfold betaPtPlane0
  simp only [betaId_cap_false]
  exact betaId_arithDP d A.card X.card (X ⊆ A) (A = X) hX (fun h => card_le_card h)
    (betaId_eq_iff A X)

theorem betaId_free_card (A : Finset BetaModelRow) : (betaModelRows \ A).card = 6 - A.card := by
  rw [betaModelRows_compl_card]

theorem betaId_ptFB (d : ℕ) (X A : Finset BetaModelRow) (hX : X.card + d = 7) :
    betaPtLine1 d X A =
      ((d : ℝ) - A.card) + max (2 - ((d : ℝ) - A.card)) 0 +
        (if X ⊆ betaModelRows \ A ∧ 1 ≤ (d : ℝ) - A.card ∧ (d : ℝ) - A.card ≤ 2 then 1 else 0)
          - 4 := by
  unfold betaPtLine1
  simp only [betaId_cap_true]
  have hA := betaIdCard_le A
  refine betaId_arithFB d A.card X.card (X ⊆ betaModelRows \ A) hX (fun h => ?_)
  have := card_le_card h
  rw [betaId_free_card] at this
  omega

theorem betaId_ptDL (d : ℕ) (X A : Finset BetaModelRow) (hX : X.card + d = 8) :
    betaPtLine1 d X A =
      ((d : ℝ) - A.card) + max (2 - ((d : ℝ) - A.card)) 0 +
        (if A = betaModelRows \ X then 1 else 0) - 4 := by
  unfold betaPtLine1
  simp only [betaId_cap_true]
  have hA := betaIdCard_le A
  have hXc : X.card ≤ 6 := betaIdCard_le X
  have hP : X ⊆ betaModelRows \ A → X.card + A.card ≤ 6 := fun h => by
    have := card_le_card h
    rw [betaId_free_card] at this
    omega
  refine betaId_arithDL d A.card X.card (X ⊆ betaModelRows \ A) (A = betaModelRows \ X) hX hP ?_
  have hsub : X ⊆ betaModelRows \ A ↔ A ⊆ betaModelRows \ X := by
    constructor
    · intro h a ha
      refine mem_sdiff.mpr ⟨betaModelRows_mem a, fun hx => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 ha
    · intro h x hx
      refine mem_sdiff.mpr ⟨betaModelRows_mem x, fun ha => ?_⟩
      exact (mem_sdiff.mp (h ha)).2 hx
  rw [hsub]
  constructor
  · rintro rfl
    refine ⟨subset_rfl, ?_⟩
    rw [betaId_free_card]; omega
  · rintro ⟨h1, h2⟩
    refine eq_of_subset_of_card_le h1 ?_
    rw [betaId_free_card]; omega

end

end CatalanCore.Uniform.Content.Generic.UR
