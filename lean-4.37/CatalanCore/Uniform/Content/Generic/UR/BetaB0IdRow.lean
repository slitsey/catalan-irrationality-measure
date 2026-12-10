module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdBase

/-! # Beta B0 Id: the pure covector row atoms (`f2 ∅`) and their caps

The flat `U = Y(p, m')` is `betaLab ∅ Y` for the covector set `Y` of size `p + m'`; every cap is
a rank formula in cardinalities (`betaFlatMeet_lab`), all of size at most `4 ≤ d`. -/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaId_pfx_mono (σ : List (Fin 3)) {i j : ℕ} (h : i ≤ j) : betaPfx σ i ⊆ betaPfx σ j := by
  intro x hx
  simp only [betaPfx, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, List.take_subset_take_left σ h hy, rfl⟩

theorem betaId_pfx_union (σ : List (Fin 3)) (p q : ℕ) :
    betaPfx σ p ∪ betaPfx σ q = betaPfx σ (max p q) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h]; exact union_eq_right.mpr (betaId_pfx_mono σ h)
  · rw [max_eq_left h]; exact union_eq_left.mpr (betaId_pfx_mono σ h)

theorem betaId_three_notMem (σ : List (Fin 3)) (i : ℕ) : (3 : Fin 4) ∉ betaPfx σ i := by
  intro h
  simp only [betaPfx, List.mem_toFinset, List.mem_map] at h
  obtain ⟨y, -, hy⟩ := h
  have := congrArg Fin.val hy
  simp at this
  have := y.isLt
  omega

/-- The covector part of `Y(p, m)`. -/
def betaIdYm (σ : List (Fin 3)) (p : ℕ) (m : Bool) : Finset (Fin 4) :=
  if m then insert 3 (betaPfx σ p) else betaPfx σ p

theorem betaIdYm_card (σ : List (Fin 3)) (hσ : σ ∈ betaPlusOrders) (p : ℕ) (hp : p ≤ 3) (m : Bool) :
    (betaIdYm σ p m).card = p + (if m then 1 else 0) := by
  have h := betaPfx_card σ hσ p (by omega)
  unfold betaIdYm
  cases m
  · simp [h]; omega
  · simp [card_insert_of_notMem (betaId_three_notMem σ p), h]; omega

theorem betaIdYm_union_pfx (σ : List (Fin 3)) (p q : ℕ) (m : Bool) :
    betaIdYm σ p m ∪ betaPfx σ q = betaIdYm σ (max p q) m := by
  unfold betaIdYm
  cases m
  · simpa using betaId_pfx_union σ p q
  · simp [Finset.insert_union, betaId_pfx_union]

theorem betaIdYm_union_three (σ : List (Fin 3)) (p : ℕ) (m : Bool) :
    betaIdYm σ p m ∪ {3} = betaIdYm σ p true := by
  unfold betaIdYm
  cases m <;> ext x <;> simp

theorem betaRowLabels_eq_lab (A : Finset BetaModelRow) : betaRowLabels A = betaLab A ∅ := by
  simp [betaLab]

theorem betaLab_empty_empty : betaLab ∅ ∅ = ∅ := by simp [betaLab, betaRowLabels]

theorem betaIdU_eq (D : BetaAtomSignature) (p : Fin 4) (m : Bool) :
    betaRowLabels ∅ ∪ betaLawY D (p, m) = betaLab ∅ (betaIdYm D.plusOrder p.val m) := by
  unfold betaLawY betaIdYm
  rw [betaCovectorPrefix_eq]
  cases m
  · simp [betaLab, betaRowLabels]
  · ext x
    simp [betaLab, betaRowLabels, betaMinusLabel]

/-- The atom of `f2 ∅ (p, m)` in cap form. -/
theorem betaId_f2_atom (D : BetaAtomSignature) (hσ : D.plusOrder ∈ betaPlusOrders)
    (hd : 4 ≤ D.dimension) (p : Fin 4) (m : Bool) :
    betaLawF2Atom D (betaRowLabels ∅ ∪ betaLawY D (p, m)) =
      betaRowAtom D (p.val + (if m then 1 else 0))
        (fun k => (p.val + (if m then 1 else 0)) + min (D.active k).card D.dimension -
          min ((D.active k).card + (p.val + (if m then 1 else 0))) D.dimension)
        (fun j => min p.val (j.val + 1)) (if m then 1 else 0) := by
  have hp := p.isLt
  have hY := betaIdYm_card D.plusOrder hσ p.val (by omega) m
  have hm : (if m then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  unfold betaLawF2Atom
  rw [betaIdU_eq]
  have hr : betaUniformRank D (betaLab ∅ (betaIdYm D.plusOrder p.val m)) = p.val + (if m then 1 else 0) := by
    unfold betaUniformRank
    rw [betaLab_card, hY]
    simp only [card_empty, zero_add]
    omega
  rw [hr]
  congr 1
  · funext k
    rw [betaRowLabels_eq_lab, betaFlatMeet_lab, hY]
    simp only [card_empty, zero_add, add_zero, empty_union, union_empty]
    omega
  · funext j
    rw [betaCovectorPrefix_eq, betaFlatMeet_lab, hY,
      betaIdYm_union_pfx]
    have h1 := betaPfx_card D.plusOrder hσ (j.val + 1) (by have := j.isLt; omega)
    have h2 := betaIdYm_card D.plusOrder hσ (max p.val (j.val + 1)) (by have := j.isLt; omega) m
    simp only [card_empty, zero_add, empty_union, h1, h2]
    have := j.isLt
    omega
  · rw [show ({betaMinusLabel} : Finset BetaFunctional) = betaLab ∅ {3} from betaMinus_eq,
      betaFlatMeet_lab, hY, empty_union, betaIdYm_union_three,
      betaIdYm_card D.plusOrder hσ p.val (by omega) true]
    simp only [card_empty, zero_add, card_singleton]
    cases m <;> simp <;> omega

end

end CatalanCore.Uniform.Content.Generic.UR
