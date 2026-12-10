module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family

/-! # Beta B0 rows: witnesses of the maximal common ranges

If the set of fibres `{k | Y ⊆ s k}` is nonempty and convex, some retained witness of the maximal
ranges of size `|Y|` (`betaB0Wit`) lies in every `s k` with `Y ⊆ s k`.  The active sets of the
fibres are monotone or antitone in each row, hence the fibre sets are convex.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0_take_mono (π : List (Fin 4)) {k k' : ℕ} (h : k ≤ k') {x : Fin 4}
    (hx : x ∈ π.take k) : x ∈ π.take k' := by
  have : π.take k = (π.take k').take k := by rw [List.take_take, min_eq_left h]
  rw [this] at hx
  exact List.mem_of_mem_take hx

theorem betaActive_mem_iff (π : List (Fin 4)) (k : Fin 5) (r : BetaModelRow) :
    r ∈ betaActiveAfter π k ↔
      (match r with
        | .a => 1 ∉ π.take k.val
        | .l₁ => 2 ∉ π.take k.val
        | .l₂ => 2 ∉ π.take k.val
        | .b => 0 ∈ π.take k.val
        | .h₁ => 3 ∈ π.take k.val
        | .h₂ => 3 ∈ π.take k.val) := by
  unfold betaActiveAfter
  cases r <;> by_cases h1 : 1 ∈ π.take k.val <;> by_cases h2 : 2 ∈ π.take k.val <;>
    by_cases h0 : 0 ∈ π.take k.val <;> by_cases h3 : 3 ∈ π.take k.val <;> simp [h0, h1, h2, h3]

/-- Each row's membership in the fibre active sets is monotone or antitone. -/
theorem betaActive_mono_or_anti (π : List (Fin 4)) (r : BetaModelRow) :
    (∀ a b : Fin 5, a ≤ b → r ∈ betaActiveAfter π a → r ∈ betaActiveAfter π b) ∨
    (∀ a b : Fin 5, a ≤ b → r ∈ betaActiveAfter π b → r ∈ betaActiveAfter π a) := by
  have hm : ∀ x : Fin 4, ∀ a b : Fin 5, a ≤ b → x ∈ π.take a.val → x ∈ π.take b.val :=
    fun x a b hab hx => betaB0_take_mono π (by exact_mod_cast hab) hx
  cases r
  · right; intro a b hab h
    rw [betaActive_mem_iff] at h ⊢
    exact fun hx => h (hm _ a b hab hx)
  · right; intro a b hab h
    rw [betaActive_mem_iff] at h ⊢
    exact fun hx => h (hm _ a b hab hx)
  · right; intro a b hab h
    rw [betaActive_mem_iff] at h ⊢
    exact fun hx => h (hm _ a b hab hx)
  · left; intro a b hab h
    rw [betaActive_mem_iff] at h ⊢
    exact hm _ a b hab h
  · left; intro a b hab h
    rw [betaActive_mem_iff] at h ⊢
    exact hm _ a b hab h
  · left; intro a b hab h
    rw [betaActive_mem_iff] at h ⊢
    exact hm _ a b hab h

/-- The fibres containing a row set form a convex set. -/
theorem betaActive_convex_sub (π : List (Fin 4)) (Y : Finset BetaModelRow) {a b c : Fin 5}
    (hab : a ≤ b) (hbc : b ≤ c) (ha : Y ⊆ betaActiveAfter π a) (hc : Y ⊆ betaActiveAfter π c) :
    Y ⊆ betaActiveAfter π b := by
  intro r hr
  rcases betaActive_mono_or_anti π r with h | h
  · exact h a b hab (ha hr)
  · exact h b c hbc (hc hr)

/-- The fibres avoiding a row set form a convex set. -/
theorem betaActive_convex_free (π : List (Fin 4)) (Y : Finset BetaModelRow) {a b c : Fin 5}
    (hab : a ≤ b) (hbc : b ≤ c) (ha : Y ⊆ betaModelRows \ betaActiveAfter π a)
    (hc : Y ⊆ betaModelRows \ betaActiveAfter π c) : Y ⊆ betaModelRows \ betaActiveAfter π b := by
  intro r hr
  have h1 := Finset.mem_sdiff.mp (ha hr)
  have h2 := Finset.mem_sdiff.mp (hc hr)
  refine Finset.mem_sdiff.mpr ⟨h1.1, fun hb => ?_⟩
  rcases betaActive_mono_or_anti π r with h | h
  · exact h2.2 (h b c hbc hb)
  · exact h1.2 (h a b hab hb)
theorem betaB0_slice_mem {α : Type} (s : Fin 5 → List α) (a b : ℕ) (hb : b < 5) (x : List α) :
    x ∈ ((List.ofFn s).drop a).take (b + 1 - a) ↔ ∃ k : Fin 5, a ≤ k.val ∧ k.val ≤ b ∧ x = s k := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hj
    refine ⟨⟨a + j, by omega⟩, by simp, by simp; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  · rintro ⟨k, h1, h2, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨k.val - a, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      have := k.isLt
      omega
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1
      ext
      simp only
      omega

theorem betaB0Rows_mem (r : BetaModelRow) : r ∈ betaB0Rows := by
  cases r <;> decide

theorem betaB0Common_mem_iff (s : Fin 5 → List BetaModelRow) (a b : ℕ) (hb : b < 5)
    (r : BetaModelRow) :
    r ∈ betaB0Common (List.ofFn s) a b ↔ ∀ k : Fin 5, a ≤ k.val → k.val ≤ b → r ∈ s k := by
  unfold betaB0Common
  rw [List.mem_filter]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩ k h1 h2
    exact h _ ((betaB0_slice_mem s a b hb _).mpr ⟨k, h1, h2, rfl⟩)
  · intro h
    refine ⟨betaB0Rows_mem r, fun x hx => ?_⟩
    obtain ⟨k, h1, h2, rfl⟩ := (betaB0_slice_mem s a b hb x).mp hx
    exact h k h1 h2

theorem betaB0Pairs_mem : ∀ a < 5, ∀ b < 5, a ≤ b → (a, b) ∈ betaB0Pairs := by
  intro a ha b hb h
  interval_cases a <;> interval_cases b <;> simp_all [betaB0Pairs]

/-- **Witness lemma.** -/
theorem betaB0_wit_exists (s : Fin 5 → List BetaModelRow) (Y : Finset BetaModelRow)
    (hconv : ∀ a b c : Fin 5, a ≤ b → b ≤ c → Y ⊆ (s a).toFinset → Y ⊆ (s c).toFinset →
      Y ⊆ (s b).toFinset)
    (hne : ∃ k : Fin 5, Y ⊆ (s k).toFinset) :
    ∃ w ∈ betaB0Wit (List.ofFn s) Y.card, ∀ k : Fin 5, Y ⊆ (s k).toFinset →
      w.toFinset ⊆ (s k).toFinset := by
  classical
  set T : Finset (Fin 5) := Finset.univ.filter fun k => Y ⊆ (s k).toFinset with hT
  have hTne : T.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, by simp [hT, hk]⟩
  set lo := T.min' hTne with hlo
  set hi := T.max' hTne with hhi
  have hlomem : lo ∈ T := Finset.min'_mem T hTne
  have hhimem : hi ∈ T := Finset.max'_mem T hTne
  have hlohi : lo ≤ hi := Finset.min'_le_max' T hTne
  have hTmem : ∀ k, k ∈ T ↔ Y ⊆ (s k).toFinset := by intro k; simp [hT]
  have hin : ∀ k : Fin 5, lo ≤ k → k ≤ hi → Y ⊆ (s k).toFinset := fun k h1 h2 =>
    hconv lo k hi h1 h2 ((hTmem _).mp hlomem) ((hTmem _).mp hhimem)
  have hbound : ∀ k, Y ⊆ (s k).toFinset → lo ≤ k ∧ k ≤ hi := fun k hk =>
    ⟨Finset.min'_le T k ((hTmem k).mpr hk), Finset.le_max' T k ((hTmem k).mpr hk)⟩
  have hcommon : Y.card ≤ (betaB0Common (List.ofFn s) lo.val hi.val).length := by
    have hsub : Y ⊆ (betaB0Common (List.ofFn s) lo.val hi.val).toFinset := by
      intro r hr
      rw [List.mem_toFinset, betaB0Common_mem_iff s _ _ hi.isLt]
      intro k h1 h2
      have := hin k (by exact_mod_cast h1) (by exact_mod_cast h2)
      simpa using this hr
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  let C : Finset (ℕ × ℕ) := ((Finset.range 5) ×ˢ (Finset.range 5)).filter fun p =>
    p.1 ≤ lo.val ∧ hi.val ≤ p.2 ∧ Y.card ≤ (betaB0Common (List.ofFn s) p.1 p.2).length
  have hCne : C.Nonempty := ⟨(lo.val, hi.val), by
    simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨lo.isLt, hi.isLt⟩, le_rfl, le_rfl, hcommon⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image C (fun p => p.2 - p.1) hCne
  simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  obtain ⟨⟨ha5, hb5⟩, halo, hhib, hlenab⟩ := hab
  have hab_le : a ≤ b := by have := hlohi; omega
  have hmaxrange : betaB0MaxRange (List.ofFn s) Y.card (a, b) = true := by
    unfold betaB0MaxRange
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨⟨hlenab, ?_⟩, ?_⟩
    · by_cases h0 : a = 0
      · exact Or.inl h0
      · right
        intro hle
        have := hmax (a - 1, b) (by
          simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, hb5⟩, by omega, hhib, hle⟩)
        simp only at this
        omega
    · by_cases h4 : b = 4
      · exact Or.inl h4
      · right
        intro hle
        have := hmax (a, b + 1) (by
          simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨ha5, by omega⟩, halo, by omega, hle⟩)
        simp only at this
        omega
  refine ⟨(betaB0Common (List.ofFn s) a b).take Y.card, ?_, ?_⟩
  · unfold betaB0Wit
    refine List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨betaB0Pairs_mem a ha5 b hb5 hab_le, hmaxrange⟩, rfl⟩
  · intro k hk r hr
    have hr' := List.mem_toFinset.mp hr
    have hrc := List.mem_of_mem_take hr'
    rw [betaB0Common_mem_iff s a b hb5] at hrc
    obtain ⟨h1, h2⟩ := hbound k hk
    have := hrc k (by have : lo.val ≤ k.val := by exact_mod_cast h1
                      omega) (by have : k.val ≤ hi.val := by exact_mod_cast h2
                                 omega)
    simpa using this

end

end CatalanCore.Uniform.Content.Generic.UR
