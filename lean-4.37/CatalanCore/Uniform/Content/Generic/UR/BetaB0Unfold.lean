module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Real

/-! # Beta B0: unfolding of the real value of row and combined atoms

`valR` of `betaRowAtom` and `betaCombAtom` in terms of the caps, the active cardinalities and the
sorted plus bounds.  Pure unfolding (BB-Kform, first layer): no inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The `m`th sorted plus bound. -/
def betaEσ (σ : List (Fin 3)) (e : Fin 4 → ℝ) (m : ℕ) : ℝ := e ((σ[m]?.getD 0).castSucc)

theorem valR_rowAtom (D : BetaAtomSignature) (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ)
    (capM : ℕ) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    (betaRowAtom D r capA capL capM).valR I e =
      (-4 - (r : ℝ) + (capL 2 : ℝ) + (capM : ℝ)) +
        (∑ k, I k * (((D.dimension - (D.active k).card : ℕ) : ℝ) + (capA k : ℝ))) +
        ((e 0 + e 1 + e 2 + e 3) -
          ((capL 0 : ℝ) * betaEσ D.plusOrder e 0 +
            ((capL 1 : ℝ) - capL 0) * betaEσ D.plusOrder e 1 +
            ((capL 2 : ℝ) - capL 1) * betaEσ D.plusOrder e 2) - (capM : ℝ) * e 3) := by
  unfold BetaEulerAtom.valR betaRowAtom betaEσ
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five]
  simp [Fin.ofNat, Fin.isValue]
  generalize D.plusOrder[0]?.getD 0 = s0
  generalize D.plusOrder[1]?.getD 0 = s1
  generalize D.plusOrder[2]?.getD 0 = s2
  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;> simp <;> ring

theorem valR_combAtom (D : BetaAtomSignature) (ε dimU : ℕ) (cap : Fin 5 → ℕ) (bounds : Fin 4 → ℤ)
    (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    (betaCombAtom D ε dimU cap bounds).valR I e =
      (∑ k, I k * (((D.dimension - ((D.active k).card + 4) : ℕ) : ℝ) + (cap k : ℝ) +
        (if (D.active k).card + 4 ≤ D.dimension then (ε : ℝ) else 0) - ((dimU + ε : ℕ) : ℝ))) +
      ∑ j, ((bounds j : ℝ) + (if j = 3 then (ε : ℝ) else 0)) * e j := by
  unfold BetaEulerAtom.valR betaCombAtom betaCombPointwise
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, Int.cast_add, Int.cast_sub, Int.cast_natCast,
    Int.cast_zero, zero_add, Int.cast_ite]
  push_cast
  ring_nf

/-! ### Label sets: rows plus covectors -/

/-- The label set of rows `A` and covector labels `Y` (inr of `Fin 4`). -/
def betaLab (A : Finset BetaModelRow) (Y : Finset (Fin 4)) : Finset BetaFunctional :=
  betaRowLabels A ∪ Y.image Sum.inr

theorem betaLab_card (A : Finset BetaModelRow) (Y : Finset (Fin 4)) :
    (betaLab A Y).card = A.card + Y.card := by
  unfold betaLab betaRowLabels
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_image] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, h⟩ := hb
  cases h

theorem betaLab_union (A A' : Finset BetaModelRow) (Y Y' : Finset (Fin 4)) :
    betaLab A Y ∪ betaLab A' Y' = betaLab (A ∪ A') (Y ∪ Y') := by
  unfold betaLab betaRowLabels
  ext x
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩))
    · exact Or.inl ⟨a, Or.inl ha, rfl⟩
    · exact Or.inr ⟨a, Or.inl ha, rfl⟩
    · exact Or.inl ⟨a, Or.inr ha, rfl⟩
    · exact Or.inr ⟨a, Or.inr ha, rfl⟩
  · rintro (⟨a, ha | ha, rfl⟩ | ⟨a, ha | ha, rfl⟩)
    · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

theorem betaFlatMeet_lab (D : BetaAtomSignature) (A A' : Finset BetaModelRow)
    (Y Y' : Finset (Fin 4)) :
    betaFlatMeet D (betaLab A Y) (betaLab A' Y') =
      min (A.card + Y.card) D.dimension + min (A'.card + Y'.card) D.dimension -
        min ((A ∪ A').card + (Y ∪ Y').card) D.dimension := by
  unfold betaFlatMeet betaUniformRank
  rw [betaLab_union, betaLab_card, betaLab_card, betaLab_card]

/-- The covector prefix of length `i` as a set of `Fin 4`. -/
def betaPfx (σ : List (Fin 3)) (i : ℕ) : Finset (Fin 4) :=
  ((σ.take i).map Fin.castSucc).toFinset

theorem betaCovectorPrefix_eq (D : BetaAtomSignature) (i : ℕ) :
    betaCovectorPrefix D i = betaLab ∅ (betaPfx D.plusOrder i) := by
  ext x
  simp only [betaCovectorPrefix, betaLab, betaPfx, betaRowLabels, betaAtomCovector,
    Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map, Finset.notMem_empty,
    false_and, exists_false, false_or]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, rfl⟩

theorem betaPfx_card (σ : List (Fin 3)) (hσ : σ ∈ betaPlusOrders) (i : ℕ) (hi : i ≤ 4) :
    (betaPfx σ i).card = min i 3 := by
  have key : ∀ σ ∈ betaPlusOrders, ∀ i ∈ List.range 5, (betaPfx σ i).card = min i 3 := by decide
  exact key σ hσ i (List.mem_range.mpr (by omega))

theorem betaMinus_eq : ({betaMinusLabel} : Finset BetaFunctional) = betaLab ∅ {3} := by
  ext x
  simp [betaLab, betaRowLabels, betaMinusLabel]

end

end CatalanCore.Uniform.Content.Generic.UR
