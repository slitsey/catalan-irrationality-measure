module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaToothWindows
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Sort

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

private theorem betaFiniteCutOrder_perm (P : Parameters) (p : ℕ) :
    (betaFiniteCutOrder P p).Perm [0,1,2,3] :=
  List.mergeSort_perm _ _

private theorem betaFiniteCutOrder_sorted (P : Parameters) (p : ℕ) :
    (betaFiniteCutOrder P p).Pairwise (fun i j => betaFiniteCuts P p i ≤ betaFiniteCuts P p j) := by
  let f := betaFiniteCuts P p
  let le := fun i j : Fin 4 => decide (f i < f j ∨ (f i = f j ∧ i ≤ j))
  have ht (a b c : Fin 4) : le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    omega
  have hl (a b : Fin 4) : (le a b || le b a) = true := by
    simp only [Bool.or_eq_true,le, decide_eq_true_eq]
    omega
  have h := ([0,1,2,3] : List (Fin 4)).pairwise_mergeSort (le := le) ht hl
  exact h.imp (by intro a b hab; simp only [le,f,decide_eq_true_eq] at hab; omega)

def betaFiniteEndpoints (P : Parameters) (p : ℕ) : List ℕ :=
  [0] ++ (betaFiniteCutOrder P p).map (betaFiniteCuts P p) ++ [p]

private theorem betaFiniteCut_lt (P : Parameters) {p : ℕ} (hp : 0 < p) (j : Fin 4) :
    betaFiniteCuts P p j < p := by
  fin_cases j <;> simp [betaFiniteCuts, Nat.mod_lt _ hp]

theorem betaFiniteEndpoints_sorted (P : Parameters) {p : ℕ} (hp : 0 < p) :
    (betaFiniteEndpoints P p).Pairwise (· ≤ ·) := by
  unfold betaFiniteEndpoints
  rw [List.append_assoc]
  apply List.Pairwise.cons
  · simp
  · change ((betaFiniteCutOrder P p).map (betaFiniteCuts P p) ++ [p]).Pairwise (· ≤ ·)
    rw [List.pairwise_append]
    refine ⟨?_,by simp,?_⟩
    · rw [List.pairwise_map]
      exact betaFiniteCutOrder_sorted P p
    · intro x hx y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      have hy' : y = p := by simpa using hy
      exact hy' ▸ (betaFiniteCut_lt P hp j).le

private theorem betaFiniteEndpoints_length (P : Parameters) (p : ℕ) :
    (betaFiniteEndpoints P p).length = 6 := by
  simp [betaFiniteEndpoints,(betaFiniteCutOrder_perm P p).length_eq]

private def betaFiniteEnd (P : Parameters) (p : ℕ) (i : Fin 6) : ℕ :=
  (betaFiniteEndpoints P p)[i.val]'(by rw [betaFiniteEndpoints_length]; exact i.isLt)

private theorem betaFiniteEnd_mono (P : Parameters) {p : ℕ} (hp : 0 < p) :
    Monotone (betaFiniteEnd P p) := by
  intro i j h
  rcases lt_or_eq_of_le h with ht | rfl
  · exact List.pairwise_iff_getElem.mp (betaFiniteEndpoints_sorted P hp) _ _ _ _ ht
  · exact le_rfl

private theorem betaFiniteEnd_zero (P : Parameters) (p : ℕ) : betaFiniteEnd P p 0 = 0 := by
  simp [betaFiniteEnd,betaFiniteEndpoints]

private theorem betaFiniteEnd_last (P : Parameters) (p : ℕ) : betaFiniteEnd P p 5 = p := by
  have hl := (betaFiniteCutOrder_perm P p).length_eq
  simp [betaFiniteEnd,betaFiniteEndpoints,List.getElem_append_right,hl]

private theorem betaFiniteLength_eq (P : Parameters) (p : ℕ) (i : Fin 5) :
    betaFiniteLength P p i = betaFiniteEnd P p i.succ - betaFiniteEnd P p i.castSucc := by
  have hn : i.val < (betaFiniteEndpoints P p).length := by rw [betaFiniteEndpoints_length]; omega
  have hm : i.val+1 < (betaFiniteEndpoints P p).length := by rw [betaFiniteEndpoints_length]; omega
  unfold betaFiniteLength betaFiniteEnd
  change ((betaFiniteEndpoints P p)[i.val+1]?.getD p) - ((betaFiniteEndpoints P p)[i.val]?.getD 0) = _
  rw [List.getElem?_eq_getElem hm,List.getElem?_eq_getElem hn]
  rfl

private theorem betaFiniteEnd_atCut (P : Parameters) (p : ℕ) (i : Fin 4) :
    betaFiniteEnd P p ⟨i.val+1,by omega⟩ =
      betaFiniteCuts P p ((betaFiniteCutOrder P p)[i.val]'(by
        rw [(betaFiniteCutOrder_perm P p).length_eq]; exact i.isLt)) := by
  have h : i.val < (betaFiniteCutOrder P p).length := by
    rw [(betaFiniteCutOrder_perm P p).length_eq]
    exact i.isLt
  simp [betaFiniteEnd,betaFiniteEndpoints,List.append_assoc,List.getElem_append_left,h]

private theorem betaFiniteActive_on (P : Parameters) {p s : ℕ} (hp : 0 < p) (i : Fin 5)
    (hl : betaFiniteEnd P p i.castSucc ≤ s) (hh : s < betaFiniteEnd P p i.succ) :
    betaFiniteActiveAt P p s = betaActiveAfter (betaFiniteCutOrder P p) i := by
  let l := betaFiniteCutOrder P p
  have hlen : l.length = 4 := (betaFiniteCutOrder_perm P p).length_eq
  have hm (j : Fin 4) : j ∈ l := by
    rw [(betaFiniteCutOrder_perm P p).mem_iff]
    fin_cases j <;> simp
  have he (j : Fin 4) : j ∈ l.take i.val ↔ betaFiniteCuts P p j ≤ s := by
    let a := l.idxOf j
    have ha : a < 4 := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr (hm j)
    have hcut : betaFiniteEnd P p ⟨a+1,by omega⟩ = betaFiniteCuts P p j := by
      rw [betaFiniteEnd_atCut P p ⟨a,ha⟩]
      rw [List.getElem_idxOf]
    rw [List.mem_take_iff_idxOf_lt (hm j), ← hcut]
    change a < i.val ↔ _
    constructor
    · intro h
      exact (betaFiniteEnd_mono P hp (show (⟨a+1,by omega⟩ : Fin 6) ≤ i.castSucc from by
        change a+1 ≤ i.val; omega)).trans hl
    · intro h
      by_contra! hc
      exact (not_le_of_gt (hh.trans_le (betaFiniteEnd_mono P hp
        (show i.succ ≤ (⟨a+1,by omega⟩ : Fin 6) from by change i.val+1 ≤ a+1; omega)))) h
  unfold betaFiniteActiveAt betaActiveAfter
  change _ = (if (1 : Fin 4) ∈ l.take i.val then ∅ else {BetaModelRow.a} : Finset BetaModelRow) ∪
    (if (2 : Fin 4) ∈ l.take i.val then ∅ else {BetaModelRow.l₁,BetaModelRow.l₂} : Finset BetaModelRow) ∪
    (if (0 : Fin 4) ∈ l.take i.val then {BetaModelRow.b} else ∅ : Finset BetaModelRow) ∪
      (if (3 : Fin 4) ∈ l.take i.val then {BetaModelRow.h₁,BetaModelRow.h₂} else ∅ : Finset BetaModelRow)
  have h₁ : (1 : Fin 4) ∈ l.take i.val ↔ (P.A 1+1)%p ≤ s := he 1
  have h₂ : (2 : Fin 4) ∈ l.take i.val ↔ P.L 1%p ≤ s := he 2
  have h₀ : (0 : Fin 4) ∈ l.take i.val ↔ P.b 1%p ≤ s := he 0
  have h₃ : (3 : Fin 4) ∈ l.take i.val ↔ P.H 1%p ≤ s := he 3
  simp only [h₁,h₂,h₀,h₃]
  split_ifs <;> simp_all <;> omega

/-- Grouping the actual residues with the same cut data gives the
five integer lengths, also when one or more of the blocks is empty. -/
theorem betaFiniteGroupedSum {M : Type*} [AddCommMonoid M] (P : Parameters) {p : ℕ}
    (hp : 0 < p) (f : Finset BetaModelRow → M) :
    (∑ s : Fin p, f (betaFiniteActiveAt P p s.val)) =
      ∑ i : Fin 5, betaFiniteLength P p i • f ((betaFiniteSignature P p).active i) := by
  let g := fun s : ℕ => f (betaFiniteActiveAt P p s)
  let E := betaFiniteEnd P p
  have h (i : Fin 5) :
      (∑ s ∈ Ico (E i.castSucc) (E i.succ), g s) =
        betaFiniteLength P p i • f ((betaFiniteSignature P p).active i) := by
    rw [betaFiniteLength_eq]
    change (∑ s ∈ Ico (E i.castSucc) (E i.succ),g s) = _
    rw [← Nat.card_Ico, ← Finset.sum_const]
    apply sum_congr rfl
    intro s hs
    rw [mem_Ico] at hs
    exact congrArg f (betaFiniteActive_on P hp i hs.1 hs.2)
  have ht : (∑ i : Fin 5, ∑ s ∈ Ico (E i.castSucc) (E i.succ), g s) =
      ∑ s ∈ Ico (E 0) (E 5), g s := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (∑ s ∈ Ico (E 0) (E 1), g s) +
      ((∑ s ∈ Ico (E 1) (E 2), g s) +
        ((∑ s ∈ Ico (E 2) (E 3), g s) +
          ((∑ s ∈ Ico (E 3) (E 4), g s) +
            (∑ s ∈ Ico (E 4) (E 5), g s)))) = _
    have hE := betaFiniteEnd_mono P hp
    rw [sum_Ico_consecutive g (hE (show (3 : Fin 6) ≤ 4 by decide)) (hE (show (4 : Fin 6) ≤ 5 by decide)),
      sum_Ico_consecutive g (hE (show (2 : Fin 6) ≤ 3 by decide)) (hE (show (3 : Fin 6) ≤ 5 by decide)),
      sum_Ico_consecutive g (hE (show (1 : Fin 6) ≤ 2 by decide)) (hE (show (2 : Fin 6) ≤ 5 by decide)),
      sum_Ico_consecutive g (hE (show (0 : Fin 6) ≤ 1 by decide)) (hE (show (1 : Fin 6) ≤ 5 by decide))]
  change (∑ s : Fin p, g s.val) = _
  rw [Fin.sum_univ_eq_sum_range g]
  calc
    _ = ∑ i : Fin 5, ∑ s ∈ Ico (E i.castSucc) (E i.succ), g s := by
      simpa only [E,betaFiniteEnd_zero,betaFiniteEnd_last,Nat.Ico_zero_eq_range] using ht.symm
    _ = _ := sum_congr rfl fun i _ => h i

end CatalanCore.Uniform.Content.Generic.UR
