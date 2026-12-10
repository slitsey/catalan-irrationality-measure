module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0F1Lt
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdPt

/-! # Beta B0, `f1` rows with `|X| < d`: the four forced rows against `F_A, F_B, F_C`

`(d - |X|, z, r) = (1,2,1), (1,3,1)` are bounded by `F_A(X)`, `(1,3,2)` by `F_B(rows \ X)`,
`(2,3,1)` by `F_C(X)`; `r = 0` is the full row.  These are inequalities between closed forms; the
retained atoms realising `F_A, F_B, F_C` are in `BetaB0F1Ret`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0F1_lift {zi mi : ℤ} {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q)
    (h : zi ≤ mi + (if P then 1 else 0)) : (zi : ℝ) ≤ (mi : ℝ) + (if Q then 1 else 0) := by
  by_cases hQ : Q
  · have hP := hPQ.mpr hQ
    simp only [hP, hQ, if_true] at h ⊢
    exact_mod_cast h
  · have hP : ¬ P := fun hp => hQ (hPQ.mp hp)
    simp only [hP, hQ, if_false, add_zero] at h ⊢
    exact_mod_cast h

theorem betaB0F1_sub_iff (X A : Finset BetaModelRow) : X ⊆ A ↔ (X \ A).card = 0 := by
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

theorem betaB0F1_eq_iff (X A : Finset BetaModelRow) :
    A = X ↔ (X \ A).card = 0 ∧ A.card ≤ X.card := by
  rw [betaId_eq_iff, betaB0F1_sub_iff]

/-- `rows \ X ⊆ rows \ A` iff `|A| + |X \ A| = |X|`. -/
theorem betaB0F1_free_iff (X A : Finset BetaModelRow) :
    betaModelRows \ X ⊆ betaModelRows \ A ↔ A.card + (X \ A).card = X.card := by
  have hA : A ⊆ betaModelRows := fun j _ => betaModelRows_mem j
  have h1 : betaModelRows \ X ⊆ betaModelRows \ A ↔ A ⊆ X := by
    constructor
    · intro h y hy
      by_contra hyX
      have : y ∈ betaModelRows \ X := Finset.mem_sdiff.mpr ⟨betaModelRows_mem y, hyX⟩
      exact (Finset.mem_sdiff.mp (h this)).2 hy
    · intro h y hy
      rw [Finset.mem_sdiff] at hy ⊢
      exact ⟨hy.1, fun hyA => hy.2 (h hyA)⟩
  rw [h1, ← betaB0_card_union]
  constructor
  · intro h; rw [Finset.union_eq_left.mpr h]
  · intro h
    have hsub : X ⊆ X ∪ A := Finset.subset_union_left
    have := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact Finset.union_eq_left.mp this.symm

theorem betaB0F1_fibre_facts (X A : Finset BetaModelRow) :
    X.card ≤ A.card + (X \ A).card ∧ (X \ A).card ≤ X.card :=
  ⟨betaB0F1_card_le X A, Finset.card_le_card Finset.sdiff_subset⟩

/-- The explicit value when every capacity is known. -/
theorem betaB0F1_val_known {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (i : Fin 4) (m : Bool)
    (r L0 L1 L2 : ℕ)
    (h0 : betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 1) = L0)
    (h1 : betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 2) = L1)
    (h2 : betaB0F1CapL d X.card (betaB0F1z i m) r (min i.val 3) = L2)
    (hM : betaB0F1CapM d X.card (betaB0F1z i m) r m = 0) :
    betaIdxValR d π σ (.f1 X i m r) I e =
      (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card (betaB0F1z i m) r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) +
      (-(r : ℝ) + (L2 : ℝ) - ((L0 : ℝ) * betaEs σ e 0 + ((L1 : ℝ) - L0) * betaEs σ e 1 +
        ((L2 : ℝ) - L1) * betaEs σ e 2)) := by
  rw [betaB0F1_val hF, h0, h1, h2, hM]
  simp

/-- The per-fibre sum bound. -/
theorem betaB0F1_sum_le {I : Fin 5 → ℝ} (hI : ∀ k, 0 ≤ I k) {F G : Fin 5 → ℝ}
    (h : ∀ k, F k ≤ G k) : ∑ k, I k * F k ≤ ∑ k, I k * G k :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hI k)

theorem betaB0F1_sum_ind (I : Fin 5 → ℝ) (M : Fin 5 → ℝ) (P : Fin 5 → Prop) [DecidablePred P] :
    ∑ k, I k * (M k + (if P k then 1 else 0)) = (∑ k, I k * M k) + ∑ k, if P k then I k else 0 := by
  simp only [mul_add, Finset.sum_add_distrib, betaB0_ite_mul]

/-! ### `(1, 2, 1)` and `(1, 3, 1)`: `F_A` -/

theorem betaB0F1_sumFA {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow)
    (z r : ℕ) (hpt : ∀ a x : ℕ, X.card + 1 = d → X.card ≤ a + x → x ≤ X.card →
      ((d - a : ℕ) : ℤ) + (betaB0F1CapA d X.card z r a x : ℤ) - ((d : ℤ) - a) ≤
        max ((r : ℤ) - ((d : ℤ) - a)) 0 + (if x = 0 ∧ a ≤ X.card then 1 else 0))
    (hX : X.card + 1 = d) :
    (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card z r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) ≤
      betaK d π I r + betaFibreMass π I (fun A => A = X) := by
  unfold betaK betaFibreMass
  rw [← betaB0F1_sum_ind I (fun k => max ((r : ℝ) - betaCR d π k) 0)
    (fun k => betaActiveAfter π k = X)]
  refine betaB0F1_sum_le hF.I_nonneg fun k => ?_
  obtain ⟨hxa, hxr⟩ := betaB0F1_fibre_facts X (betaActiveAfter π k)
  have h := betaB0F1_lift (P := (X \ betaActiveAfter π k).card = 0 ∧
      (betaActiveAfter π k).card ≤ X.card) (Q := betaActiveAfter π k = X)
    (betaB0F1_eq_iff X _).symm (hpt _ _ hX hxa hxr)
  push_cast at h
  unfold betaCR
  linarith

/-! ### `(1, 3, 2)`: `F_B`, and `(2, 3, 1)`: `F_C` -/

theorem betaB0F1_sumFB {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (z r : ℕ)
    (hpt : ∀ a x : ℕ, X.card ≤ a + x → x ≤ X.card →
      ((d - a : ℕ) : ℤ) + (betaB0F1CapA d X.card z r a x : ℤ) - ((d : ℤ) - a) ≤
        max ((r : ℤ) - ((d : ℤ) - a)) 0 +
          (if a + x = X.card ∧ 1 ≤ (d : ℤ) - a ∧ (d : ℤ) - a ≤ 2 then 1 else 0)) :
    (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card z r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) ≤
      betaK d π I r + ∑ k, if betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π k ∧
        1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0 := by
  unfold betaK
  rw [← betaB0F1_sum_ind I (fun k => max ((r : ℝ) - betaCR d π k) 0)
    (fun k => betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π k ∧
      1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2)]
  refine betaB0F1_sum_le hF.I_nonneg fun k => ?_
  obtain ⟨hxa, hxr⟩ := betaB0F1_fibre_facts X (betaActiveAfter π k)
  have hQ : (betaModelRows \ X ⊆ betaModelRows \ betaActiveAfter π k ∧
      1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2) ↔
      ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card = X.card ∧
        1 ≤ (d : ℤ) - (betaActiveAfter π k).card ∧ (d : ℤ) - (betaActiveAfter π k).card ≤ 2) := by
    unfold betaCR
    rw [betaB0F1_free_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;>
      first | exact_mod_cast h2 | exact_mod_cast h3
  have h := betaB0F1_lift hQ.symm (hpt _ _ hxa hxr)
  push_cast at h
  unfold betaCR at h ⊢
  linarith

theorem betaB0F1_sumFC {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (z r : ℕ)
    (hpt : ∀ a x : ℕ, X.card ≤ a + x → x ≤ X.card →
      ((d - a : ℕ) : ℤ) + (betaB0F1CapA d X.card z r a x : ℤ) - ((d : ℤ) - a) ≤
        max ((r : ℤ) - ((d : ℤ) - a)) 0 +
          (if x = 0 ∧ 1 ≤ (d : ℤ) - a ∧ (d : ℤ) - a ≤ 2 then 1 else 0)) :
    (∑ k, I k * ((((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
        ((betaB0F1CapA d X.card z r (betaActiveAfter π k).card
          (X \ betaActiveAfter π k).card : ℕ) : ℝ)) - betaCR d π k)) ≤
      betaK d π I r + ∑ k, if X ⊆ betaActiveAfter π k ∧
        1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0 := by
  unfold betaK
  rw [← betaB0F1_sum_ind I (fun k => max ((r : ℝ) - betaCR d π k) 0)
    (fun k => X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2)]
  refine betaB0F1_sum_le hF.I_nonneg fun k => ?_
  obtain ⟨hxa, hxr⟩ := betaB0F1_fibre_facts X (betaActiveAfter π k)
  have hQ : (X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2) ↔
      ((X \ betaActiveAfter π k).card = 0 ∧
        1 ≤ (d : ℤ) - (betaActiveAfter π k).card ∧ (d : ℤ) - (betaActiveAfter π k).card ≤ 2) := by
    unfold betaCR
    rw [betaB0F1_sub_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;>
      first | exact_mod_cast h2 | exact_mod_cast h3
  have h := betaB0F1_lift hQ.symm (hpt _ _ hxa hxr)
  push_cast at h
  unfold betaCR at h ⊢
  linarith

/-! ### The four value bounds -/

theorem betaB0F1_A121 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (hi : i.val = 2) (hX : X.card + 1 = d) :
    betaIdxValR d π σ (.f1 X i false 1) I e ≤ betaFA d π σ I e X := by
  have hz : betaB0F1z i false = 2 := by simp [betaB0F1z, hi]
  rw [betaB0F1_val_known hF X i false 1 0 1 1 (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz]; unfold betaB0F1CapM betaB0F1s; simp; omega), hz]
  have hs := betaB0F1_sumFA hF hd X 2 1
    (fun a x hX hxa hxr => betaB0F1_pt121 d X.card a x hd hX hxa hxr) hX
  unfold betaFA
  push_cast
  linarith

theorem betaB0F1_A131 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (hi : i.val = 3) (hX : X.card + 1 = d) :
    betaIdxValR d π σ (.f1 X i false 1) I e ≤ betaFA d π σ I e X := by
  obtain ⟨-, s2, -, -, -⟩ := betaB0F1_sorted hF
  obtain ⟨s1, -, -, -, -⟩ := betaB0F1_sorted hF
  have hz : betaB0F1z i false = 3 := by simp [betaB0F1z, hi]
  rw [betaB0F1_val_known hF X i false 1 0 0 1 (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz]; unfold betaB0F1CapM betaB0F1s; simp; omega), hz]
  have hs := betaB0F1_sumFA hF hd X 3 1
    (fun a x hX hxa hxr => betaB0F1_pt131 d X.card a x hd hX hxa hxr) hX
  unfold betaFA
  push_cast
  linarith

theorem betaB0F1_A132 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (hi : i.val = 3) (hX : X.card + 1 = d) :
    betaIdxValR d π σ (.f1 X i false 2) I e ≤ betaFB d π σ I e (betaModelRows \ X) := by
  have hz : betaB0F1z i false = 3 := by simp [betaB0F1z, hi]
  rw [betaB0F1_val_known hF X i false 2 0 1 2 (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz]; unfold betaB0F1CapM betaB0F1s; simp; omega), hz]
  have hs := betaB0F1_sumFB hF X 3 2
    (fun a x hxa hxr => betaB0F1_pt132 d X.card a x hd hX hxa hxr)
  unfold betaFB
  push_cast
  linarith

theorem betaB0F1_A231 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (hi : i.val = 3) (hX : X.card + 2 = d) :
    betaIdxValR d π σ (.f1 X i false 1) I e ≤ betaFC d π σ I e X := by
  have hz : betaB0F1z i false = 3 := by simp [betaB0F1z, hi]
  rw [betaB0F1_val_known hF X i false 1 0 0 1 (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz, hi]; unfold betaB0F1CapL betaB0F1s; omega)
    (by rw [hz]; unfold betaB0F1CapM betaB0F1s; simp; omega), hz]
  have hs := betaB0F1_sumFC hF X 3 1
    (fun a x hxa hxr => betaB0F1_pt231 d X.card a x hd hX hxa hxr)
  unfold betaFC
  push_cast
  linarith

end

end CatalanCore.Uniform.Content.Generic.UR
