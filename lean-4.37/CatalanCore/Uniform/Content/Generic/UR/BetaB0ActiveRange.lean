module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family

/-! # Beta B0: the maximal-range witness covers any admissible range (active version)

Generic over a five-term family `f : Fin 5 → List BetaModelRow` of row lists (the active lists of a
type, or any family) whose membership is *contiguous* in the position: a row present at positions
`i ≤ k` is present at every `j` between.  For `X` of size at least `n` contained in some `f k`, the
witness list `betaB0Wit (betaB0List5 f) n` contains a `w` (the first `n` common rows of a maximal
range) with `w ⊆ f k` at every `k` where `X ⊆ f k`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

noncomputable section

/-- The five lists of a family, as the list `betaB0Common` reads. -/
def betaB0List5 (f : Fin 5 → List BetaModelRow) : List (List BetaModelRow) :=
  [f 0, f 1, f 2, f 3, f 4]

theorem betaB0Act_eq_list5 (D : BetaB0Sig) : betaB0Act D = betaB0List5 D.active := rfl

theorem betaB0_mem_window (f : Fin 5 → List BetaModelRow) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 4)
    (s : List BetaModelRow) :
    s ∈ ((betaB0List5 f).drop a).take (b + 1 - a) ↔ ∃ j : Fin 5, a ≤ j.val ∧ j.val ≤ b ∧ s = f j := by
  interval_cases b <;> interval_cases a <;>
    simp [betaB0List5, Fin.exists_fin_succ]

theorem betaB0_rows_mem (r : BetaModelRow) : r ∈ betaB0Rows := by cases r <;> decide

theorem betaB0_common_mem_act (f : Fin 5 → List BetaModelRow) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 4)
    (r : BetaModelRow) :
    r ∈ betaB0Common (betaB0List5 f) a b ↔ ∀ j : Fin 5, a ≤ j.val → j.val ≤ b → r ∈ f j := by
  unfold betaB0Common
  rw [List.mem_filter]
  simp only [List.all_eq_true, decide_eq_true_eq, betaB0_mem_window f a b hab hb]
  constructor
  · rintro ⟨-, h⟩ j h1 h2
    exact h _ ⟨j, h1, h2, rfl⟩
  · intro h
    refine ⟨betaB0_rows_mem r, ?_⟩
    rintro s ⟨j, h1, h2, rfl⟩
    exact h j h1 h2

/-- Extension of a range, with at least `n` common rows, to a maximal one. -/
theorem betaB0_extend (f : Fin 5 → List BetaModelRow) (n : ℕ) :
    ∀ N a b : ℕ, a + (4 - b) = N → a ≤ b → b ≤ 4 →
      n ≤ (betaB0Common (betaB0List5 f) a b).length →
      ∃ a' b' : ℕ, a' ≤ a ∧ b ≤ b' ∧ a' ≤ b' ∧ b' ≤ 4 ∧
        betaB0MaxRange (betaB0List5 f) n (a', b') = true := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN hab hb hn
    by_cases h1 : 0 < a ∧ n ≤ (betaB0Common (betaB0List5 f) (a - 1) b).length
    · obtain ⟨a', b', c1, c2, c3, c4, c5⟩ := ih ((a - 1) + (4 - b)) (by omega) (a - 1) b rfl
        (by omega) hb h1.2
      exact ⟨a', b', by omega, c2, c3, c4, c5⟩
    by_cases h2 : b < 4 ∧ n ≤ (betaB0Common (betaB0List5 f) a (b + 1)).length
    · obtain ⟨a', b', c1, c2, c3, c4, c5⟩ := ih (a + (4 - (b + 1))) (by omega) a (b + 1) rfl
        (by omega) (by omega) h2.2
      exact ⟨a', b', c1, by omega, c3, c4, c5⟩
    refine ⟨a, b, le_rfl, le_rfl, hab, hb, ?_⟩
    simp only [betaB0MaxRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr (fun h => h1 ⟨by omega, h⟩)
    · by_cases hb4 : b = 4
      · exact Or.inl hb4
      · exact Or.inr (fun h => h2 ⟨by omega, h⟩)

/-- **Active-range witness.**  If `f` is contiguous and `X ⊆ f k0` has at least `n` rows, some
witness of a maximal common range of size `n` lies in every `f k` that contains `X`. -/
theorem betaB0_active_witness (f : Fin 5 → List BetaModelRow)
    (hcont : ∀ i j k : Fin 5, i ≤ j → j ≤ k → ∀ r, r ∈ f i → r ∈ f k → r ∈ f j)
    (n : ℕ) (X : Finset BetaModelRow) (hn : n ≤ X.card) (k0 : Fin 5)
    (hk0 : ∀ r ∈ X, r ∈ f k0) :
    ∃ w ∈ betaB0Wit (betaB0List5 f) n,
      ∀ k : Fin 5, (∀ r ∈ X, r ∈ f k) → ∀ r ∈ w, r ∈ f k := by
  classical
  let S : Finset (Fin 5) := Finset.univ.filter fun k => ∀ r ∈ X, r ∈ f k
  have hne : S.Nonempty := ⟨k0, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk0⟩
  let a := S.min' hne
  let b := S.max' hne
  have ha : ∀ r ∈ X, r ∈ f a := by
    have := Finset.min'_mem S hne
    simpa [S] using this
  have hb : ∀ r ∈ X, r ∈ f b := by
    have := Finset.max'_mem S hne
    simpa [S] using this
  have hab : a ≤ b := Finset.min'_le_max' S hne
  have hX : ∀ j : Fin 5, a.val ≤ j.val → j.val ≤ b.val → ∀ r ∈ X, r ∈ f j :=
    fun j h1 h2 r hr => hcont a j b h1 h2 r (ha r hr) (hb r hr)
  have hab' : a.val ≤ b.val := hab
  have hb4 : b.val ≤ 4 := by omega
  have hcard : n ≤ (betaB0Common (betaB0List5 f) a.val b.val).length := by
    refine hn.trans ?_
    refine (Finset.card_le_card (t := (betaB0Common (betaB0List5 f) a.val b.val).toFinset)
      ?_).trans (List.toFinset_card_le _)
    intro r hr
    rw [List.mem_toFinset, betaB0_common_mem_act f _ _ hab' hb4]
    exact fun j h1 h2 => hX j h1 h2 r hr
  obtain ⟨a', b', c1, c2, c3, c4, c5⟩ := betaB0_extend f n _ a.val b.val rfl hab' hb4 hcard
  have hpair : (a', b') ∈ betaB0Pairs := by
    interval_cases b' <;> interval_cases a' <;> simp [betaB0Pairs]
  refine ⟨_, List.mem_map.mpr ⟨(a', b'), List.mem_filter.mpr ⟨hpair, c5⟩, rfl⟩, ?_⟩
  intro k hk r hr
  have hkS : k ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
  have h1 : a ≤ k := Finset.min'_le S k hkS
  have h2 : k ≤ b := Finset.le_max' S k hkS
  have hr' := List.mem_of_mem_take hr
  rw [betaB0_common_mem_act f _ _ c3 c4] at hr'
  exact hr' k (by have : a.val ≤ k.val := h1; omega) (by have : k.val ≤ b.val := h2; omega)

/-- The active lists of a type are contiguous in the position (no hypothesis on the cut order). -/
theorem betaB0_active_cont (π : List (Fin 4)) :
    ∀ i j k : Fin 5, i ≤ j → j ≤ k → ∀ r, r ∈ betaB0Active π i → r ∈ betaB0Active π k →
      r ∈ betaB0Active π j := by
  intro i j k hij hjk r hi hk
  have mono : ∀ x : Fin 4, ∀ p q : ℕ, p ≤ q → x ∈ π.take p → x ∈ π.take q := by
    intro x p q hpq hx
    have : π.take p = (π.take q).take p := by rw [List.take_take, Nat.min_eq_left hpq]
    rw [this] at hx
    exact List.mem_of_mem_take hx
  have hij' : i.val ≤ j.val := hij
  have hjk' : j.val ≤ k.val := hjk
  have m1 := fun x => mono x i.val j.val hij'
  have m2 := fun x => mono x j.val k.val hjk'
  unfold betaB0Active at hi hk ⊢
  dsimp only at hi hk ⊢
  cases r <;> simp_all only [List.mem_append, List.mem_ite_nil_left, List.mem_ite_nil_right,
    List.mem_cons, List.not_mem_nil, or_false, false_or, not_false_eq_true, true_and, and_true,
    reduceCtorEq, BetaModelRow.noConfusion] <;> tauto

end

end CatalanCore.Uniform.Content.Generic.UR
