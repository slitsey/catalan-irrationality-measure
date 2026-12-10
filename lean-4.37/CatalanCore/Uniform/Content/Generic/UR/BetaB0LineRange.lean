module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family

/-! # Beta B0 lines: maximal free ranges cover every admissible range

The set of positions `k` where a row set `X` is free is an interval of `{0..4}` (a row is active on
an up- or down-set of positions).  Every interval with `s` common rows lies in an inclusion-maximal
range with `s` common rows (`betaB0MaxRange`), and the first `s` common rows of that range, the
witness of `betaB0Wit`, are free at every position of the range.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### Generic list facts -/

theorem betaB0_common_mem (S : List (List BetaModelRow)) (a b : ℕ) (r : BetaModelRow) :
    r ∈ betaB0Common S a b ↔ r ∈ betaB0Rows ∧
      ∀ (j : ℕ) (hj : j < S.length), a ≤ j → j ≤ b → r ∈ S[j] := by
  unfold betaB0Common
  rw [List.mem_filter, List.all_eq_true]
  simp only [decide_eq_true_eq]
  refine and_congr Iff.rfl ⟨fun h j hj haj hjb => ?_, fun h t ht => ?_⟩
  · apply h
    rw [List.mem_iff_getElem]
    refine ⟨j - a, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    simp only [List.length_take, List.length_drop] at hi
    simp only [List.getElem_take, List.getElem_drop]
    exact h (a + i) (by omega) (by omega) (by omega)

theorem betaB0_maxrange_exists (S : List (List BetaModelRow)) (s : ℕ) :
    ∀ (n lo hi : ℕ), lo + (4 - hi) = n → lo ≤ hi → hi ≤ 4 →
      s ≤ (betaB0Common S lo hi).length →
      ∃ ab ∈ betaB0Pairs, betaB0MaxRange S s ab = true ∧ ab.1 ≤ lo ∧ hi ≤ ab.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlh hh4 hs
    by_cases h1 : 0 < lo ∧ s ≤ (betaB0Common S (lo - 1) hi).length
    · obtain ⟨ab, hab, hm, g1, g2⟩ := ih (n - 1) (by omega) (lo - 1) hi (by omega) (by omega) hh4 h1.2
      exact ⟨ab, hab, hm, by omega, g2⟩
    by_cases h2 : hi < 4 ∧ s ≤ (betaB0Common S lo (hi + 1)).length
    · obtain ⟨ab, hab, hm, g1, g2⟩ := ih (n - 1) (by omega) lo (hi + 1) (by omega) (by omega) (by omega) h2.2
      exact ⟨ab, hab, hm, g1, by omega⟩
    refine ⟨(lo, hi), ?_, ?_, le_refl _, le_refl _⟩
    · have hl4 : lo ≤ 4 := by omega
      interval_cases lo <;> interval_cases hi <;> simp [betaB0Pairs] at hlh ⊢
    · simp only [betaB0MaxRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      refine ⟨⟨hs, ?_⟩, ?_⟩
      · by_cases h : lo = 0
        · exact Or.inl h
        · exact Or.inr (fun hh => h1 ⟨by omega, hh⟩)
      · by_cases h : hi = 4
        · exact Or.inl h
        · exact Or.inr (fun hh => h2 ⟨by omega, hh⟩)

theorem betaB0_wit_mem (S : List (List BetaModelRow)) (s : ℕ) (ab : ℕ × ℕ)
    (hab : ab ∈ betaB0Pairs) (hm : betaB0MaxRange S s ab = true) :
    (betaB0Common S ab.1 ab.2).take s ∈ betaB0Wit S s := by
  unfold betaB0Wit
  exact List.mem_map.mpr ⟨ab, List.mem_filter.mpr ⟨hab, hm⟩, rfl⟩

theorem betaB0_maxrange_len (S : List (List BetaModelRow)) (s : ℕ) (ab : ℕ × ℕ)
    (hm : betaB0MaxRange S s ab = true) : s ≤ (betaB0Common S ab.1 ab.2).length := by
  simp only [betaB0MaxRange, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1.1

/-! ### Convexity of the free positions -/

theorem betaB0_take_mono (π : List (Fin 4)) {i j : ℕ} (h : i ≤ j) {x : Fin 4}
    (hx : x ∈ π.take i) : x ∈ π.take j := by
  have : π.take i = (π.take j).take i := by rw [List.take_take, min_eq_left h]
  rw [this] at hx
  exact List.mem_of_mem_take hx

/-- The label whose presence in the cut prefix decides whether a row is free. -/
def betaRowLabel : BetaModelRow → Fin 4
  | .a => 1 | .l₁ => 2 | .l₂ => 2 | .b => 0 | .h₁ => 3 | .h₂ => 3

/-- The rows `a, l₁, l₂` are free exactly after their cut; `b, h₁, h₂` exactly before. -/
def betaRowFreeAfter : BetaModelRow → Bool
  | .a => true | .l₁ => true | .l₂ => true | .b => false | .h₁ => false | .h₂ => false

theorem betaB0_free_iff (π : List (Fin 4)) (k : Fin 5) (r : BetaModelRow) :
    r ∈ betaModelRows \ betaActiveAfter π k ↔
      (if betaRowFreeAfter r then betaRowLabel r ∈ π.take k.val
        else betaRowLabel r ∉ π.take k.val) := by
  cases r <;> simp [betaActiveAfter, betaModelRows, betaRowFreeAfter, betaRowLabel] <;>
    split_ifs <;> simp_all

theorem betaB0_free_convex (π : List (Fin 4)) (i j l : Fin 5) (hij : i ≤ j) (hjl : j ≤ l)
    (r : BetaModelRow) (hi : r ∈ betaModelRows \ betaActiveAfter π i)
    (hl : r ∈ betaModelRows \ betaActiveAfter π l) : r ∈ betaModelRows \ betaActiveAfter π j := by
  have h1 : i.val ≤ j.val := hij
  have h2 : j.val ≤ l.val := hjl
  rw [betaB0_free_iff] at hi hl ⊢
  by_cases hf : betaRowFreeAfter r = true
  · simp only [hf, ite_true] at hi ⊢
    exact betaB0_take_mono π h1 hi
  · simp only [hf] at hl ⊢
    exact fun h => hl (betaB0_take_mono π h2 h)

/-! ### The cover -/

theorem betaB0_free_mem (π : List (Fin 4)) (k : Fin 5) (r : BetaModelRow) :
    r ∈ betaB0Diff betaB0Rows (betaB0Active π k) ↔ r ∈ betaModelRows \ betaActiveAfter π k := by
  rw [← List.mem_toFinset, betaB0Diff_eq, betaB0Rows_toFinset, betaB0Active_eq]

theorem betaB0_free_get (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (k : Fin 5)
    (hk : k.val < (betaB0FreeL (betaB0Sig d π σ)).length) :
    (betaB0FreeL (betaB0Sig d π σ))[k.val] = betaB0Diff betaB0Rows (betaB0Active π k) := by
  fin_cases k <;> rfl

theorem betaB0_free_length (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    (betaB0FreeL (betaB0Sig d π σ)).length = 5 := rfl

theorem betaB0_free_cover (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (s : ℕ)
    (X : Finset BetaModelRow) (hs : s ≤ X.card) (k0 : Fin 5)
    (hk0 : X ⊆ betaModelRows \ betaActiveAfter π k0) :
    ∃ w ∈ betaB0Wit (betaB0FreeL (betaB0Sig d π σ)) s, w.length = s ∧ w.Nodup ∧
      ∀ k : Fin 5, X ⊆ betaModelRows \ betaActiveAfter π k →
        w.toFinset ⊆ betaModelRows \ betaActiveAfter π k := by
  set S := betaB0FreeL (betaB0Sig d π σ) with hSdef
  have hlen : S.length = 5 := betaB0_free_length d π σ
  have hget : ∀ (j : ℕ) (hj : j < S.length) (r : BetaModelRow),
      r ∈ S[j] ↔ r ∈ betaModelRows \ betaActiveAfter π ⟨j, by omega⟩ := by
    intro j hj r
    have := betaB0_free_get d π σ ⟨j, by omega⟩ hj
    rw [show S[j] = _ from this]
    exact betaB0_free_mem π ⟨j, by omega⟩ r
  set K : Finset (Fin 5) := Finset.univ.filter fun k => X ⊆ betaModelRows \ betaActiveAfter π k
    with hK
  have hk0K : k0 ∈ K := by simp [hK, hk0]
  have hne : K.Nonempty := ⟨k0, hk0K⟩
  have hloK := K.min'_mem hne
  have hhiK := K.max'_mem hne
  have hlo : ∀ k ∈ K, K.min' hne ≤ k := fun k hk => K.min'_le k hk
  have hhi : ∀ k ∈ K, k ≤ K.max' hne := fun k hk => K.le_max' k hk
  have hlh : K.min' hne ≤ K.max' hne := hlo _ hhiK
  have hbetween : ∀ k : Fin 5, K.min' hne ≤ k → k ≤ K.max' hne →
      X ⊆ betaModelRows \ betaActiveAfter π k := by
    intro k h1 h2 r hr
    have a1 : X ⊆ betaModelRows \ betaActiveAfter π (K.min' hne) := by
      simpa [hK] using hloK
    have a2 : X ⊆ betaModelRows \ betaActiveAfter π (K.max' hne) := by
      simpa [hK] using hhiK
    exact betaB0_free_convex π _ _ _ h1 h2 r (a1 hr) (a2 hr)
  have hcard : s ≤ (betaB0Common S (K.min' hne).val (K.max' hne).val).length := by
    refine hs.trans ?_
    refine (Finset.card_le_card (t := (betaB0Common S (K.min' hne).val
      (K.max' hne).val).toFinset) ?_).trans (List.toFinset_card_le _)
    intro r hr
    rw [List.mem_toFinset, betaB0_common_mem]
    refine ⟨by cases r <;> decide, fun j hj h1 h2 => ?_⟩
    rw [hget j hj]
    exact hbetween ⟨j, by omega⟩ h1 h2 hr
  obtain ⟨ab, hab, hm, g1, g2⟩ := betaB0_maxrange_exists S s _ (K.min' hne).val
    (K.max' hne).val rfl hlh (by have := (K.max' hne).2; omega) hcard
  have hwit := betaB0_wit_mem S s ab hab hm
  obtain ⟨hl, hnd⟩ := betaB0Wit_spec S s hwit
  refine ⟨_, hwit, hl, hnd, fun k hk => ?_⟩
  have hkK : k ∈ K := by simp [hK, hk]
  have c1 := hlo k hkK
  have c2 := hhi k hkK
  intro r hr
  rw [List.mem_toFinset] at hr
  have hr' := List.mem_of_mem_take hr
  rw [betaB0_common_mem] at hr'
  have := hr'.2 k.val (by omega) (by have : (K.min' hne).val ≤ k.val := c1; omega)
    (by have : k.val ≤ (K.max' hne).val := c2; omega)
  rw [hget k.val (by omega)] at this
  simpa using this

end

end CatalanCore.Uniform.Content.Generic.UR
