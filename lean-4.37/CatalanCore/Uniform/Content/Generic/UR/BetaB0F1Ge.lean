module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Val

/-! # Beta B0, `f1` rows with `|X| ≥ d`

The forced row on `rows X` and the covector set `Y(i, m)` with `|X| ≥ d` has the value of a pure
covector row (paper B0-CORRECTED-THEOREM, forced rows, "if `k ≥ d`").  The only peer fact used is
`BetaB0IdPure` (the value of the pure rows), an explicit hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### Sorted plus bounds -/

theorem betaB0F1_le_of_or {x y : ℝ} {P : Prop} (h : x < y ∨ (x = y ∧ P)) : x ≤ y := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

/-- `u ≤ v ≤ w ≤ 1`, `u ≤ 1/2 ≤ w`, from the `BetaFeas` fields. -/
theorem betaB0F1_sorted {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaEs σ e 0 ≤ betaEs σ e 1 ∧ betaEs σ e 1 ≤ betaEs σ e 2 ∧ betaEs σ e 2 ≤ 1 ∧
      betaEs σ e 0 ≤ 1 / 2 ∧ 1 / 2 ≤ betaEs σ e 2 := by
  have hs := hF.sorted
  have hp := hF.plus
  have hpair := hF.e_pair
  have hz := hF.e_zero
  have c0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have c1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have c2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hs <;>
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hs <;>
    replace h1 := betaB0F1_le_of_or h1 <;>
    replace h2 := betaB0F1_le_of_or h2 <;>
    replace h3 := betaB0F1_le_of_or h3 <;>
    simp only [c0, c1, c2] at h1 h2 h3 <;>
    simp only [betaEs, betaEσ] <;>
    simp <;>
    rcases hpair with h4 | h4 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2]

/-! ### Capacities when `d ≤ |X|` -/

theorem betaB0F1CapL_ge (d ρ z r q : ℕ) (hρ : d ≤ ρ) (hq : q ≤ d) (hz : z ≤ d) :
    betaB0F1CapL d ρ z r q = r + q - z := by
  unfold betaB0F1CapL betaB0F1s; omega

theorem betaB0F1CapM_ge (d ρ z r : ℕ) (m : Bool) (hρ : d ≤ ρ) (hd : 1 ≤ d) (hz : z ≤ d) :
    betaB0F1CapM d ρ z r m = r + (if m then 1 else 0) - z := by
  unfold betaB0F1CapM betaB0F1s; cases m <;> simp <;> omega

/-- The per-fibre inequality for `d ≤ |X|`. -/
theorem betaB0F1_ptGe (d ρ z r a x : ℕ) (hd : 4 ≤ d) (hz : z ≤ 4) (hρ : d ≤ ρ) (hr : r ≤ z)
    (hxa : ρ ≤ a + x) :
    ((d - a : ℕ) : ℤ) + (betaB0F1CapA d ρ z r a x : ℤ) - ((d : ℤ) - a) ≤
      max ((r : ℤ) - ((d : ℤ) - a)) 0 := by
  unfold betaB0F1CapA betaB0F1s
  omega

theorem betaB0F1_ptGe_real (d ρ z r a x : ℕ) (hd : 4 ≤ d) (hz : z ≤ 4) (hρ : d ≤ ρ) (hr : r ≤ z)
    (hxa : ρ ≤ a + x) :
    (((d - a : ℕ) : ℝ) + (betaB0F1CapA d ρ z r a x : ℝ)) - ((d : ℝ) - a) ≤
      max ((r : ℝ) - ((d : ℝ) - a)) 0 := by
  have h := (Int.cast_le (R := ℝ)).2 (betaB0F1_ptGe d ρ z r a x hd hz hρ hr hxa)
  push_cast at h
  exact h

/-- The constant part, against the pure row `(p, m')` with `p + m' = r`. -/
theorem betaB0F1_constGe (d ρ r : ℕ) (hd : 4 ≤ d) (hρ : d ≤ ρ) (i : Fin 4) (m : Bool)
    (hr : r ≤ betaB0F1z i m) (f : ℕ → ℝ) (h1 : f 0 ≤ f 1) (h2 : f 1 ≤ f 2) (h3 : f 2 ≤ 1) :
    (-(r : ℝ) +
        ((betaB0F1CapL d ρ (betaB0F1z i m) r (min i.val 3) : ℕ) : ℝ) +
        ((betaB0F1CapM d ρ (betaB0F1z i m) r m : ℕ) : ℝ) / 2 -
        (((betaB0F1CapL d ρ (betaB0F1z i m) r (min i.val 1) : ℕ) : ℝ) * f 0 +
          (((betaB0F1CapL d ρ (betaB0F1z i m) r (min i.val 2) : ℕ) : ℝ) -
            (betaB0F1CapL d ρ (betaB0F1z i m) r (min i.val 1) : ℕ)) * f 1 +
          (((betaB0F1CapL d ρ (betaB0F1z i m) r (min i.val 3) : ℕ) : ℝ) -
            (betaB0F1CapL d ρ (betaB0F1z i m) r (min i.val 2) : ℕ)) * f 2)) ≤
        -(∑ l ∈ Finset.range (if (m = true ∧ r = betaB0F1z i m) then i.val else r), f l) -
          (if (m = true ∧ r = betaB0F1z i m) then 1 / 2 else 0) := by
  have hz : betaB0F1z i m ≤ 4 := by unfold betaB0F1z; have := i.isLt; cases m <;> simp <;> omega
  have hi3 := i.isLt
  rw [betaB0F1CapL_ge d ρ _ r _ hρ (by omega) (by omega),
    betaB0F1CapL_ge d ρ _ r _ hρ (by omega) (by omega),
    betaB0F1CapL_ge d ρ _ r _ hρ (by omega) (by omega),
    betaB0F1CapM_ge d ρ _ r m hρ (by omega) (by omega)]
  obtain ⟨i, hi⟩ := i
  unfold betaB0F1z at hr ⊢
  simp only at hr ⊢
  have hcase : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by cases m <;> simp at hr <;> omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl <;> interval_cases i <;> cases m <;>
    first
    | (simp at hr; done)
    | (simp [Finset.sum_range_succ, min_def] <;> nlinarith [h1, h2, h3])

theorem betaB0F1_card_le (X A : Finset BetaModelRow) : X.card ≤ A.card + (X \ A).card := by
  have := Finset.card_le_card_sdiff_add_card (s := X) (t := A)
  omega

theorem betaB0F1_z_le (i : Fin 4) (m : Bool) : betaB0F1z i m ≤ 4 := by
  unfold betaB0F1z; have := i.isLt; cases m <;> simp <;> omega

/-- `|X| ≥ d`: the forced row is dominated by a pure covector row `f2 ∅ p m'`. -/
theorem betaB0F1_ge (hPure : BetaB0IdPure) {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)}
    {I : Fin 5 → ℝ} {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d)
    (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (r : ℕ) (hk : d ≤ X.card)
    (hr : r ≤ betaB0F1z i m) :
    ∃ (p : Fin 4) (m' : Bool),
      betaIdxValR d π σ (.f1 X i m r) I e ≤ betaIdxValR d π σ (.f2 ∅ p m') I e := by
  obtain ⟨s1, s2, s3, -, -⟩ := betaB0F1_sorted hF
  have hz := betaB0F1_z_le i m
  have hc := betaB0F1_constGe d X.card r hd hk i m hr (betaEs σ e) s1 s2 s3
  have hzi : betaB0F1z i m ≤ 4 := hz
  set P : ℕ := if (m = true ∧ r = betaB0F1z i m) then i.val else r with hP
  set m' : Bool := decide (m = true ∧ r = betaB0F1z i m) with hm'
  have hP3 : P < 4 := by
    rw [hP]
    by_cases h : (m = true ∧ r = betaB0F1z i m)
    · rw [if_pos h]; exact i.isLt
    · rw [if_neg h]
      have := i.isLt
      unfold betaB0F1z at hr h
      cases m <;> simp at hr h <;> omega
  have hpr : P + (if m' = true then 1 else 0) = r := by
    by_cases h : (m = true ∧ r = betaB0F1z i m)
    · have hm'' : m' = true := by rw [hm']; simp [h]
      rw [hP, if_pos h, hm'', if_pos rfl]
      have hm1 := h.1
      have h2 := h.2
      unfold betaB0F1z at h2
      rw [hm1] at h2
      simp at h2 ⊢
      omega
    · have hm'' : m' = false := by rw [hm']; simp [h]
      rw [hP, if_neg h, hm'']
      simp
  refine ⟨⟨P, hP3⟩, m', ?_⟩
  rw [betaB0F1_val hF, hPure d π σ I e hF hd ⟨P, hP3⟩ m']
  have hpr' : P + (if m' = true then 1 else 0) = r := hpr
  simp only [hpr']
  have hsum : ∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i m) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k) ≤ betaK d π I r := by
    unfold betaK
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hF.I_nonneg k)
    unfold betaCR
    exact betaB0F1_ptGe_real d X.card _ r _ _ hd hz hk hr (betaB0F1_card_le X _)
  have hcm : (if (m = true ∧ r = betaB0F1z i m) then (1 : ℝ) / 2 else 0) =
      (if m' = true then 1 / 2 else 0) := by
    rw [hm']; by_cases h : (m = true ∧ r = betaB0F1z i m) <;> simp [h]
  rw [hcm] at hc
  have hcm2 : ∑ l ∈ Finset.range P, betaEs σ e l = ∑ l ∈ Finset.range P, betaEs σ e l := rfl
  linarith [hsum, hc]

end

end CatalanCore.Uniform.Content.Generic.UR
