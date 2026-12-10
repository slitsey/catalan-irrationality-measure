module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Bridge

/-! # Beta B0: BB-feas, the guards of a type put the point read from the forms in `BetaFeas`

At a real `x > 0`, if the dimension, cut and plus guards of the type `(d, π, σ)` hold at the floors of
the seven forms, then `(betaPointI S π x, betaPointE S x)` is in the polytope `BetaFeas d π σ`.
The two linear identities used are `2H - A - 2L + b + q - 2h = 0` (the scheme's definition) and
`F₆ = F₅ + 1/2`.  Nothing depends on the design: no guard on `S` is used.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

theorem betaT_nonneg (S : BetaScheme) (κ : Fin 7) (x : ℝ) : 0 ≤ betaT S κ x := by
  unfold betaT; linarith [Int.floor_le (betaFormAt S κ x)]

theorem betaT_lt_one (S : BetaScheme) (κ : Fin 7) (x : ℝ) : betaT S κ x < 1 := by
  unfold betaT; linarith [Int.lt_floor_add_one (betaFormAt S κ x)]

theorem betaEnvAt_get (S : BetaScheme) (x : ℝ) (κ : Fin 7) :
    ((betaEnvAt S x)[6 - κ.val]?.getD 0) = ⌊betaFormAt S κ x⌋ := by
  fin_cases κ <;> rfl

theorem betaCmpAff_cont (S : BetaScheme) (a b : BetaSC) (x : ℝ) :
    (betaCmpAff S a b).cont (betaEnvAt S x) x =
      ((b.u : ℝ) - a.u) + (b.ε : ℝ) * betaT S b.κ x - (a.ε : ℝ) * betaT S a.κ x := by
  have ha := betaIcpt_eq a.κ
  have hb := betaIcpt_eq b.κ
  have ha' : ((betaIcpt a.κ : ℚ) : ℝ) = (betaIcpt2 a.κ : ℝ) / 2 := by rw [ha]; push_cast; ring
  have hb' : ((betaIcpt b.κ : ℚ) : ℝ) = (betaIcpt2 b.κ : ℝ) / 2 := by rw [hb]; push_cast; ring
  simp only [betaCmpAff, Affine.cont, Coeff.eval, ICoeff.eval, betaEnvAt_get, betaT, betaFormAt]
  push_cast
  rw [ha', hb']
  ring

theorem betaTrueGuard_cont (env : List ℤ) (x : ℝ) : betaTrueGuard.cont env x := by
  simp [betaTrueGuard, Guard.cont, Affine.cont, Coeff.eval, ICoeff.eval]

theorem betaChainGuard_cont {α : Type} (g : α → α → Guard) (env : List ℤ) (x : ℝ) :
    ∀ l : List α, (betaChainGuard g l).cont env x ↔ chainHolds (fun a b => (g a b).cont env x) l
  | [] => by simp [betaChainGuard, chainHolds, betaTrueGuard_cont]
  | [a] => by simp [betaChainGuard, chainHolds, betaTrueGuard_cont]
  | a :: b :: rest => by
    simp only [betaChainGuard, chainHolds, Guard.cont]
    rw [betaChainGuard_cont g env x (b :: rest)]

/-! ### The identities among the seven fractional parts -/

theorem betaForm_identity (S : BetaScheme) (x : ℝ) :
    2 * betaFormAt S 3 x - betaFormAt S 1 x - 2 * betaFormAt S 2 x + betaFormAt S 0 x +
      betaFormAt S 4 x - betaFormAt S 5 x - betaFormAt S 6 x = -1 / 2 := by
  have hlin : (2 * S.Hdeg - S.A - 2 * S.L + S.b + S.q - 2 * S.h : ℚ) = 0 := by
    simp only [BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L, BetaScheme.A]
    ring
  have hR : (2 * (S.Hdeg : ℝ) - S.A - 2 * S.L + S.b + S.q - 2 * S.h) = 0 := by
    exact_mod_cast hlin
  simp only [betaFormAt, betaIcpt, betaSlope]
  simp
  linear_combination x⁻¹ * hR

theorem betaForm6 (S : BetaScheme) (x : ℝ) : betaFormAt S 6 x = betaFormAt S 5 x + 1 / 2 := by
  simp only [betaFormAt, betaIcpt, betaSlope]
  simp
  ring

theorem betaT6_cases (S : BetaScheme) (x : ℝ) :
    (betaT S 5 x < 1 / 2 ∧ betaT S 6 x = betaT S 5 x + 1 / 2) ∨
      (1 / 2 ≤ betaT S 5 x ∧ betaT S 6 x = betaT S 5 x - 1 / 2) := by
  have h6 := betaForm6 S x
  have hf1 := Int.floor_le (betaFormAt S 5 x)
  have hf2 := Int.lt_floor_add_one (betaFormAt S 5 x)
  unfold betaT
  by_cases h : betaFormAt S 5 x - ⌊betaFormAt S 5 x⌋ < 1 / 2
  · left
    refine ⟨h, ?_⟩
    have : ⌊betaFormAt S 6 x⌋ = ⌊betaFormAt S 5 x⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [this, h6]; ring
  · right
    push_neg at h
    refine ⟨h, ?_⟩
    have : ⌊betaFormAt S 6 x⌋ = ⌊betaFormAt S 5 x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this, h6]; push_cast; ring

/-- The dimension guard says `d = 5 + 2n₃ - n₁ - 2n₂ + n₀ + n₄ - n₅ - n₆`. -/
theorem betaDimGuard_cont (S : BetaScheme) (d : ℕ) (x : ℝ)
    (h : (betaDimGuard S d).cont (betaEnvAt S x) x) :
    (d : ℤ) = 5 + 2 * ⌊betaFormAt S 3 x⌋ - ⌊betaFormAt S 1 x⌋ - 2 * ⌊betaFormAt S 2 x⌋ +
      ⌊betaFormAt S 0 x⌋ + ⌊betaFormAt S 4 x⌋ - ⌊betaFormAt S 5 x⌋ - ⌊betaFormAt S 6 x⌋ := by
  simp only [betaDimGuard, Guard.cont, betaDimI, IExpr.cont, ICoeff.eval, betaForm_cont] at h
  simp only [Bool.false_eq_true, if_false] at h
  omega

/-- The relation among the fractional parts, with `d` the dimension. -/
theorem betaT_relation (S : BetaScheme) (d : ℕ) (x : ℝ)
    (h : (betaDimGuard S d).cont (betaEnvAt S x) x) :
    2 * betaT S 3 x - betaT S 1 x - 2 * betaT S 2 x + betaT S 0 x + betaT S 4 x - betaT S 5 x -
      betaT S 6 x = 9 / 2 - (d : ℝ) := by
  have hd := betaDimGuard_cont S d x h
  have hdR : (d : ℝ) = 5 + 2 * (⌊betaFormAt S 3 x⌋ : ℝ) - ⌊betaFormAt S 1 x⌋ -
      2 * ⌊betaFormAt S 2 x⌋ + ⌊betaFormAt S 0 x⌋ + ⌊betaFormAt S 4 x⌋ - ⌊betaFormAt S 5 x⌋ -
      ⌊betaFormAt S 6 x⌋ := by exact_mod_cast hd
  have hi := betaForm_identity S x
  unfold betaT
  linarith

/-! ### Guards as lexicographic orders -/

theorem lex_trans {n : ℕ} (f : Fin n → ℝ) {a b c : Fin n}
    (h1 : f a < f b ∨ (f a = f b ∧ a ≤ b)) (h2 : f b < f c ∨ (f b = f c ∧ b ≤ c)) :
    f a < f c ∨ (f a = f c ∧ a ≤ c) := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

theorem cmp_iff {n : ℕ} (a b : Fin n) (ta tb : ℝ) :
    (if decide (¬ a ≤ b) = true then 0 < tb - ta else 0 ≤ tb - ta) ↔
      (ta < tb ∨ (ta = tb ∧ a ≤ b)) := by
  by_cases h : a ≤ b
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, and_true]
    constructor
    · intro h0; rcases h0.lt_or_eq with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h1 | h1) <;> linarith
  · simp only [h, not_false_eq_true, decide_true, if_true, and_false, or_false]
    constructor <;> intro h1 <;> linarith

theorem chainHolds_congr {α : Type} {r s : α → α → Prop} (h : ∀ a b, r a b ↔ s a b) :
    ∀ l : List α, chainHolds r l ↔ chainHolds s l
  | [] => by simp [chainHolds]
  | [a] => by simp [chainHolds]
  | a :: b :: rest => by
    simp only [chainHolds]
    rw [h a b, chainHolds_congr h (b :: rest)]

/-- The cut guard: the cut residues are lexicographically sorted along `π`. -/
theorem betaCutGuard_pairwise (S : BetaScheme) (π : List (Fin 4)) (x : ℝ)
    (h : (betaCutGuard S π).cont (betaEnvAt S x) x) :
    π.Pairwise fun a b =>
      betaT S (Fin.castLE (by norm_num) a) x < betaT S (Fin.castLE (by norm_num) b) x ∨
        (betaT S (Fin.castLE (by norm_num) a) x = betaT S (Fin.castLE (by norm_num) b) x ∧
          a ≤ b) := by
  unfold betaCutGuard at h
  rw [betaChainGuard_cont] at h
  have key : ∀ a b : Fin 4, (betaCmp S (betaCutSC a) (betaCutSC b) (decide (¬ a ≤ b))).cont
      (betaEnvAt S x) x ↔
      (betaT S (Fin.castLE (by norm_num) a) x < betaT S (Fin.castLE (by norm_num) b) x ∨
        (betaT S (Fin.castLE (by norm_num) a) x = betaT S (Fin.castLE (by norm_num) b) x ∧
          a ≤ b)) := by
    intro a b
    simp only [betaCmp, Guard.cont, betaCmpAff_cont, betaCutSC]
    rw [← cmp_iff a b]
    simp
  rw [chainHolds_congr key] at h
  exact (chainHolds_iff_pairwise _ (fun a b c h1 h2 =>
    lex_trans (fun j : Fin 4 => betaT S (Fin.castLE (by norm_num) j) x) h1 h2) π).mp h

theorem betaPlusSC_valE (S : BetaScheme) (x : ℝ) (a : Fin 3) :
    ((betaPlusSC a).u : ℝ) + ((betaPlusSC a).ε : ℝ) * betaT S (betaPlusSC a).κ x =
      betaPointE S x a.castSucc := by
  fin_cases a <;> simp [betaPlusSC, betaPointE] <;> ring

/-- The plus guard: the bounds are lexicographically sorted along `σ`. -/
theorem betaPlusGuard_pairwise (S : BetaScheme) (σ : List (Fin 3)) (x : ℝ)
    (h : (betaPlusGuard S σ).cont (betaEnvAt S x) x) :
    σ.Pairwise fun a b => betaPointE S x a.castSucc < betaPointE S x b.castSucc ∨
      (betaPointE S x a.castSucc = betaPointE S x b.castSucc ∧ a ≤ b) := by
  unfold betaPlusGuard at h
  rw [betaChainGuard_cont] at h
  have key : ∀ a b : Fin 3, (betaCmp S (betaPlusSC a) (betaPlusSC b) (decide (¬ a ≤ b))).cont
      (betaEnvAt S x) x ↔
      (betaPointE S x a.castSucc < betaPointE S x b.castSucc ∨
        (betaPointE S x a.castSucc = betaPointE S x b.castSucc ∧ a ≤ b)) := by
    intro a b
    have ha := betaPlusSC_valE S x a
    have hb := betaPlusSC_valE S x b
    simp only [betaCmp, Guard.cont, betaCmpAff_cont]
    rw [← cmp_iff a b]
    have : ((betaPlusSC b).u : ℝ) - (betaPlusSC a).u + (betaPlusSC b).ε * betaT S (betaPlusSC b).κ x -
        (betaPlusSC a).ε * betaT S (betaPlusSC a).κ x =
        betaPointE S x b.castSucc - betaPointE S x a.castSucc := by rw [← ha, ← hb]; ring
    rw [this]
  rw [chainHolds_congr key] at h
  exact (chainHolds_iff_pairwise (fun a b : Fin 3 => betaPointE S x a.castSucc <
      betaPointE S x b.castSucc ∨ (betaPointE S x a.castSucc = betaPointE S x b.castSucc ∧ a ≤ b))
    (fun a b c h1 h2 => lex_trans (fun j : Fin 3 => betaPointE S x j.castSucc) h1 h2) σ).mp h

/-! ### Cardinalities of the active sets and the mean -/

/-- `|A_i|` as an explicit count of the four row groups. -/
def betaCardAt (π : List (Fin 4)) (i : Fin 5) : ℕ :=
  let past := π.take i.val
  (if 1 ∈ past then 0 else 1) + (if 2 ∈ past then 0 else 2) + (if 0 ∈ past then 1 else 0) +
    (if 3 ∈ past then 2 else 0)

theorem betaActiveAfter_card (π : List (Fin 4)) (i : Fin 5) :
    (betaActiveAfter π i).card = betaCardAt π i := by
  unfold betaActiveAfter betaCardAt
  dsimp only
  split_ifs <;> decide

theorem betaMeanA (S : BetaScheme) (x : ℝ) (π : List (Fin 4)) (hπ : π ∈ betaCutOrders) :
    ∑ i : Fin 5, betaPointI S π x i * (((betaActiveAfter π i).card : ℕ) : ℝ) =
      3 + betaT S 1 x + 2 * betaT S 2 x - betaT S 0 x - 2 * betaT S 3 x := by
  simp only [betaActiveAfter_card]
  simp only [betaCutOrders, List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases hπ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Fin.sum_univ_five, betaPointI, betaEndAt, betaCardAt]
    norm_num [Fin.castLE]
    ring

theorem betaCutOrders_length : ∀ π ∈ betaCutOrders, π.length = 4 := by decide

theorem betaPointI_sum (S : BetaScheme) (π : List (Fin 4)) (x : ℝ) :
    ∑ i, betaPointI S π x i = 1 := by
  simp [Fin.sum_univ_five, betaPointI, betaEndAt]

theorem betaPointI_nonneg (S : BetaScheme) (π : List (Fin 4)) (x : ℝ) (hπ : π ∈ betaCutOrders)
    (hp : π.Pairwise fun a b =>
      betaT S (Fin.castLE (by norm_num) a) x < betaT S (Fin.castLE (by norm_num) b) x ∨
        (betaT S (Fin.castLE (by norm_num) a) x = betaT S (Fin.castLE (by norm_num) b) x ∧
          a ≤ b)) (i : Fin 5) : 0 ≤ betaPointI S π x i := by
  have hlen := betaCutOrders_length π hπ
  obtain ⟨p0, p1, p2, p3, rfl⟩ : ∃ p0 p1 p2 p3 : Fin 4, π = [p0, p1, p2, p3] := by
    match π, hlen with
    | [p0, p1, p2, p3], _ => exact ⟨p0, p1, p2, p3, rfl⟩
  obtain ⟨h0, hp1⟩ := List.pairwise_cons.mp hp
  obtain ⟨h1, hp2⟩ := List.pairwise_cons.mp hp1
  obtain ⟨h2, -⟩ := List.pairwise_cons.mp hp2
  have h01 := h0 p1 (by simp)
  have h12 := h1 p2 (by simp)
  have h23 := h2 p3 (by simp)
  have le : ∀ {a b : ℝ} {c d : Fin 4}, (a < b ∨ (a = b ∧ c ≤ d)) → a ≤ b := by
    rintro a b c d (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  have t0 := betaT_nonneg S (Fin.castLE (by norm_num) p0) x
  have t3 := betaT_lt_one S (Fin.castLE (by norm_num) p3) x
  have e01 := le h01
  have e12 := le h12
  have e23 := le h23
  fin_cases i <;> simp [betaPointI, betaEndAt] <;> linarith

/-- **BB-feas.** The guards of the type `(d, π, σ)` at the floors of the forms at `x` put the point
`(betaPointI S π x, betaPointE S x)` in the polytope `BetaFeas d π σ`. -/
theorem betaFeas_of_guards (S : BetaScheme) (x : ℝ) (d : ℕ) (hd : d ∈ betaDims)
    (π : List (Fin 4)) (hπ : π ∈ betaCutOrders) (σ : List (Fin 3)) (hσ : σ ∈ betaPlusOrders)
    (hgd : (betaDimGuard S d).cont (betaEnvAt S x) x)
    (hgc : (betaCutGuard S π).cont (betaEnvAt S x) x)
    (hgp : (betaPlusGuard S σ).cont (betaEnvAt S x) x) :
    BetaFeas d π σ (betaPointI S π x) (betaPointE S x) := by
  have hrel := betaT_relation S d x hgd
  have hcases := betaT6_cases S x
  have hT := fun κ => betaT_nonneg S κ x
  have hT1 := fun κ => betaT_lt_one S κ x
  refine ⟨?_, hπ, hσ, betaPointI_nonneg S π x hπ (betaCutGuard_pairwise S π x hgc),
    betaPointI_sum S π x, ?_, ?_, ?_, betaPlusGuard_pairwise S σ x hgp, ?_⟩
  · simp only [betaDims, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · simp [betaPointE]
  · simp only [betaPointE]
    exact ⟨by simpa using hT 4, by simpa using hT1 4⟩
  · simp only [betaPointE]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨by simp; linarith, by simp; linarith [hT 5], by simp; linarith [hT 5]⟩
      -- placeholder closes below
    · right
      refine ⟨by simp; linarith, by simp; linarith [hT1 5], by simp; linarith⟩
  · have hm := betaMeanA S x π hπ
    have hs := betaPointI_sum S π x
    have : ∑ i : Fin 5, betaPointI S π x i * ((d : ℝ) - ((betaActiveAfter π i).card : ℝ)) =
        (d : ℝ) - ∑ i : Fin 5, betaPointI S π x i * ((betaActiveAfter π i).card : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [this, hm]
    simp only [betaPointE]
    simp
    linarith

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaFeas_of_guards
