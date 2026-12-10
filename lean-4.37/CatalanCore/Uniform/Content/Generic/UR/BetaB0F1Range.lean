module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Conv

/-! # Beta B0, `f1` rows: the maximal common ranges contain every witness range

`betaB0_wit_exists`: if a set `W` of `k` rows lies in the sets `S_a` of a nonempty convex set of
fibres, some witness of `betaB0Wit S k` lies in every such `S_a`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL CatalanCore.Uniform.Content.Generic.Eval

noncomputable section

theorem betaB0F1_mem_slice {α : Type} (S : List α) (a n : ℕ) (s : α) :
    s ∈ (S.drop a).take n ↔ ∃ j, j < n ∧ S[a + j]? = some s := by
  rw [List.mem_iff_getElem?]
  simp only [List.getElem?_take, List.getElem?_drop]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, ?_⟩
    · by_contra h; simp [h] at hj
    · simpa [show j < n from by by_contra h; simp [h] at hj] using hj
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by simpa [hj] using h⟩

theorem betaB0F1_rows_all (r : BetaModelRow) : r ∈ betaB0Rows := by cases r <;> decide

theorem betaB0F1_mem_common (S : List (List BetaModelRow)) (a b : ℕ) (r : BetaModelRow) :
    r ∈ betaB0Common S a b ↔ ∀ j, j < b + 1 - a → ∀ s, S[a + j]? = some s → r ∈ s := by
  unfold betaB0Common
  rw [List.mem_filter, List.all_eq_true]
  simp only [decide_eq_true_eq, betaB0F1_mem_slice]
  constructor
  · rintro ⟨-, h⟩ j hj s hs
    exact h s ⟨j, hj, hs⟩
  · intro h
    refine ⟨betaB0F1_rows_all r, ?_⟩
    rintro s ⟨j, hj, hs⟩
    exact h j hj s hs

theorem betaB0F1_pair_mem (a b : ℕ) (h : a ≤ b) (hb : b ≤ 4) : (a, b) ∈ betaB0Pairs := by
  interval_cases b <;> interval_cases a <;> simp [betaB0Pairs]

theorem betaB0F1_pair_le : ∀ ab ∈ betaB0Pairs, ab.2 ≤ 4 := by decide

/-- Existence of a maximal range containing a given one. -/
theorem betaB0F1_range_exists (S : List (List BetaModelRow)) (k lo hi : ℕ) (hlh : lo ≤ hi)
    (hhi : hi ≤ 4) (hk : k ≤ (betaB0Common S lo hi).length) :
    ∃ a b, a ≤ lo ∧ hi ≤ b ∧ (a, b) ∈ betaB0Pairs ∧ betaB0MaxRange S k (a, b) = true := by
  classical
  let P : Finset (ℕ × ℕ) := ((Finset.range 5) ×ˢ (Finset.range 5)).filter
    fun ab => ab.1 ≤ lo ∧ hi ≤ ab.2 ∧ k ≤ (betaB0Common S ab.1 ab.2).length
  have hne : P.Nonempty := ⟨(lo, hi), by simp [P]; omega⟩
  obtain ⟨⟨a, b⟩, hmem, hmax⟩ := Finset.exists_max_image P (fun ab => ab.2 - ab.1) hne
  simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨⟨ha5, hb5⟩, ha, hb, hlen⟩ := hmem
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · exact betaB0F1_pair_mem a b (by omega) (by omega)
  · simp only [betaB0MaxRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨hlen, ?_⟩, ?_⟩
    · by_cases ha0 : a = 0
      · exact Or.inl ha0
      · right
        intro hh
        have := hmax (a - 1, b) (by
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, hb5⟩, by omega, hb, hh⟩)
        simp only at this
        omega
    · by_cases hb4 : b = 4
      · exact Or.inl hb4
      · right
        intro hh
        have := hmax (a, b + 1) (by
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨ha5, by omega⟩, ha, by omega, hh⟩)
        simp only at this
        omega

/-- **The witness lemma.** -/
theorem betaB0F1_wit_exists (S : List (List BetaModelRow)) (hlen : S.length = 5)
    (hconv : ∀ a b c : ℕ, a ≤ b → b ≤ c → c < 5 → ∀ r, r ∈ S.getD a [] → r ∈ S.getD c [] →
      r ∈ S.getD b [])
    (k : ℕ) (W : Finset BetaModelRow) (hW : W.card = k) (kk0 : ℕ) (hkk0 : kk0 < 5)
    (hT : ∀ r ∈ W, r ∈ S.getD kk0 []) :
    ∃ w ∈ betaB0Wit S k, ∀ kk, kk < 5 → (∀ r ∈ W, r ∈ S.getD kk []) → ∀ r ∈ w, r ∈ S.getD kk [] := by
  classical
  let T : Finset ℕ := (Finset.range 5).filter fun kk => ∀ r ∈ W, r ∈ S.getD kk []
  have hTne : T.Nonempty := ⟨kk0, by simp [T]; exact ⟨hkk0, hT⟩⟩
  set lo := T.min' hTne with hlo
  set hi := T.max' hTne with hhi
  have hloT : lo ∈ T := Finset.min'_mem T hTne
  have hhiT : hi ∈ T := Finset.max'_mem T hTne
  have hlh : lo ≤ hi := Finset.min'_le_max' T hTne
  simp only [T, Finset.mem_filter, Finset.mem_range] at hloT hhiT
  have hhi4 : hi ≤ 4 := by omega
  have hmid : ∀ kk, lo ≤ kk → kk ≤ hi → ∀ r ∈ W, r ∈ S.getD kk [] :=
    fun kk h1 h2 r hr => hconv lo kk hi h1 h2 hhiT.1 r (hloT.2 r hr) (hhiT.2 r hr)
  have hget : ∀ kk, kk < 5 → S[kk]? = some (S.getD kk []) := by
    intro kk hkk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hWc : W.toList.toFinset ⊆ (betaB0Common S lo hi).toFinset := by
    intro r hr
    rw [List.mem_toFinset, betaB0F1_mem_common]
    intro j hj s hs
    have hkk : lo + j ≤ hi := by omega
    rw [hget (lo + j) (by omega)] at hs
    cases hs
    exact hmid (lo + j) (by omega) hkk r (by simpa using hr)
  have hk : k ≤ (betaB0Common S lo hi).length := by
    have h1 := Finset.card_le_card hWc
    rw [Finset.toList_toFinset, List.toFinset_card_of_nodup (betaB0Common_nodup S lo hi)] at h1
    omega
  obtain ⟨a, b, ha, hb, hpair, hmaxr⟩ := betaB0F1_range_exists S k lo hi hlh hhi4 hk
  refine ⟨(betaB0Common S a b).take k, ?_, ?_⟩
  · unfold betaB0Wit
    exact List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨hpair, hmaxr⟩, rfl⟩
  · intro kk hkk hall r hr
    have hr' := (List.take_subset _ _) hr
    rw [betaB0F1_mem_common] at hr'
    have hkkT : kk ∈ T := by simp [T]; exact ⟨hkk, hall⟩
    have h1 : lo ≤ kk := Finset.min'_le T kk hkkT
    have h2 : kk ≤ hi := Finset.le_max' T kk hkkT
    have hb4 : b ≤ 4 := betaB0F1_pair_le (a, b) hpair
    have := hr' (kk - a) (by omega) (S.getD kk []) (by
      have : a + (kk - a) = kk := by omega
      rw [this]; exact hget kk hkk)
    exact this

end

end CatalanCore.Uniform.Content.Generic.UR
