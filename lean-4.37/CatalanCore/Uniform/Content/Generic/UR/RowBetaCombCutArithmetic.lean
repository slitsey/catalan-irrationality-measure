module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteModel

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

def betaCombPositiveCoordinate (d : ℕ) (ε : Bool) (a : ℕ) : ℕ :=
  ((a : ℤ) - (9-((d : ℤ)-1+(if ε then (1 : ℤ) else 0)))).toNat

def betaCombNegativeCoordinate (d : ℕ) (ε : Bool) (a : ℕ) : ℕ :=
  ((a : ℤ) - ((d : ℤ)-1+(if ε then (1 : ℤ) else 0))).toNat

def betaCombPlusCapacity (d : ℕ) (ε : Bool) (A : Finset BetaModelRow) : ℕ :=
  betaCombPositiveCoordinate d ε (3+(betaModelRows \ A).card) -
    betaCombPositiveCoordinate d ε (betaModelRows \ A).card

theorem betaModelRows_mem (j : BetaModelRow) : j ∈ betaModelRows := by
  cases j <;> decide

private theorem betaModelRows_card : betaModelRows.card = 6 := by decide

private theorem betaModelRows_card_le (A : Finset BetaModelRow) : A.card ≤ 6 := by
  rw [← betaModelRows_card]
  exact card_le_card (fun j _ => betaModelRows_mem j)

theorem betaModelRows_compl_card (A : Finset BetaModelRow) :
    (betaModelRows \ A).card = 6-A.card := by
  rw [card_sdiff_of_subset (fun j _ => betaModelRows_mem j),betaModelRows_card]

theorem betaCombPlusCapacity_eq (d : ℕ) (ε : Bool) (A : Finset BetaModelRow) :
    betaCombPlusCapacity d ε A = min 3 (d-(A.card + if ε then 0 else 1)) := by
  have hA := betaModelRows_card_le A
  unfold betaCombPlusCapacity betaCombPositiveCoordinate
  rw [betaModelRows_compl_card]
  cases ε <;> simp (config := {failIfUnchanged := false}) <;> omega

theorem betaCombLine_positive (d : ℕ) (ε : Bool) (X : Finset BetaModelRow)
    (J : Finset (Fin 3))
    (h : betaCombPositiveCoordinate d ε X.card <
      betaCombPositiveCoordinate d ε (J.card+X.card)) :
    let r := d-((betaModelRows \ X).card + if ε then 0 else 1)
    min (3-J.card) r < min 3 r := by
  have hX := betaModelRows_card_le X
  have hJ : J.card ≤ 3 := by simpa using card_le_univ J
  have hJ₀ : 0 < J.card := by
    by_contra! hz
    have he : J.card = 0 := by omega
    simp [he] at h
  let r := d-((betaModelRows \ X).card+if ε then 0 else 1)
  have hr : 3-J.card < r := by
    unfold betaCombPositiveCoordinate at h
    unfold r
    rw [betaModelRows_compl_card]
    cases ε <;> simp (config := {failIfUnchanged := false}) at h ⊢ <;> omega
  have h3 : 3-J.card < 3 := by omega
  exact (min_le_left _ _).trans_lt (lt_min h3 hr)

theorem betaCombPlane_positive (d : ℕ) (ε : Bool) (X : Finset BetaModelRow)
    (J : Finset (Fin 3))
    (h : betaCombNegativeCoordinate d ε X.card <
      betaCombNegativeCoordinate d ε (J.card+X.card)) :
    d-(X.card + if ε then 0 else 1) < J.card := by
  have hJ₀ : 0 < J.card := by
    by_contra! hz
    have he : J.card = 0 := by omega
    simp [he] at h
  unfold betaCombNegativeCoordinate at h
  cases ε <;> simp (config := {failIfUnchanged := false}) at h ⊢ <;> omega

theorem betaFindFirst_le {ι α : Type*} [DecidableEq ι] [Preorder α] (b : ι → α) (J : Finset ι)
    (l : List ι) (u : ι) (hl : l.Pairwise (fun i j => b i ≤ b j))
    (hJ : J.Nonempty) (hmem : ∀ j ∈ J, j ∈ l) :
    let j := (l.find? (· ∈ J)).getD u
    j ∈ J ∧ ∀ k ∈ J, b j ≤ b k := by
  induction l with
  | nil =>
      obtain ⟨j,hj⟩ := hJ
      exact (List.not_mem_nil (hmem j hj)).elim
  | cons a l ih =>
      rcases List.pairwise_cons.mp hl with ⟨ha,hl⟩
      by_cases h : a ∈ J
      · have hf : (((a::l).find? (· ∈ J)).getD u) = a := by simp [List.find?,h]
        rw [hf]
        refine ⟨h,fun k hk => ?_⟩
        rcases List.mem_cons.mp (hmem k hk) with rfl | ht
        · exact le_rfl
        · exact ha k ht
      · have hm : ∀ k ∈ J, k ∈ l := by
          intro k hk
          rcases List.mem_cons.mp (hmem k hk) with rfl | ht
          · exact (h hk).elim
          · exact ht
        simpa only [List.find?,h,decide_false,↓reduceIte] using ih hl hm

end CatalanCore.Uniform.Content.Generic.UR
