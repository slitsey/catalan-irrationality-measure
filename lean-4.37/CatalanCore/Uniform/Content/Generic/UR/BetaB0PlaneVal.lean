module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdPt

/-! # Beta B0 planes: the value of an arbitrary plane atom, and the plus-bound order facts

For a feasible point and any `X, J, j`:

* `ε = 1`: the plane has value `K_1 - e_j + E[X ⊆ A_i, 1 ≤ c_i]`;
* `ε = 0`: the plane has value `K_2 - 1/2 - e_j + E[X ⊆ A_i, 2 ≤ c_i]`.

Also: the order facts on the sorted plus bounds `u ≤ v ≤ w`, the pivot facts of the six plus orders,
and the two `K` identities used at `d = 2, 3`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### Pointwise arithmetic -/

theorem betaPl_arith1 (d a : ℕ) (P : Prop) [Decidable P] :
    ((d - (a + 4) : ℕ) : ℝ) +
      ((if P ∨ min 3 (d - a) = 0 then min 3 (d - a) else min 3 (d - a) - 1 : ℕ) : ℝ) +
      (if a + 4 ≤ d then 1 else 0) - 3 =
    ((d : ℝ) - a) + max (1 - ((d : ℝ) - a)) 0 + (if P ∧ 1 ≤ (d : ℝ) - a then 1 else 0) - 4 := by
  have c1 : (1 : ℝ) ≤ (d : ℝ) - a ↔ a + 1 ≤ d := by
    rw [le_sub_iff_add_le]; norm_cast; omega
  simp only [c1]
  have key : ((d - (a + 4) : ℕ) : ℤ) +
      ((if P ∨ min 3 (d - a) = 0 then min 3 (d - a) else min 3 (d - a) - 1 : ℕ) : ℤ) +
      (if a + 4 ≤ d then 1 else 0) - 3 =
      ((d : ℤ) - a) + max (1 - ((d : ℤ) - a)) 0 +
        (if P ∧ a + 1 ≤ d then 1 else 0) - 4 := by
    by_cases hp : P <;> simp [hp] <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (1 - ((d : ℝ) - a)) 0 = (((max (1 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaPl_arith0 (d a : ℕ) (P : Prop) [Decidable P] :
    ((d - (a + 4) : ℕ) : ℝ) +
      ((if P ∨ min 3 (d - (a + 1)) = 0 then min 3 (d - (a + 1)) else min 3 (d - (a + 1)) - 1 : ℕ)
        : ℝ) - 2 =
    ((d : ℝ) - a) + max (2 - ((d : ℝ) - a)) 0 + (if P ∧ 2 ≤ (d : ℝ) - a then 1 else 0) - 4 := by
  have c1 : (2 : ℝ) ≤ (d : ℝ) - a ↔ a + 2 ≤ d := by
    rw [le_sub_iff_add_le]; norm_cast; omega
  simp only [c1]
  have key : ((d - (a + 4) : ℕ) : ℤ) +
      ((if P ∨ min 3 (d - (a + 1)) = 0 then min 3 (d - (a + 1)) else min 3 (d - (a + 1)) - 1 : ℕ)
        : ℤ) - 2 =
      ((d : ℤ) - a) + max (2 - ((d : ℤ) - a)) 0 +
        (if P ∧ a + 2 ≤ d then 1 else 0) - 4 := by
    by_cases hp : P <;> simp [hp] <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (2 - ((d : ℝ) - a)) 0 = (((max (2 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaPl_pt1 (d : ℕ) (X A : Finset BetaModelRow) :
    betaPtPlane1 d X A = ((d : ℝ) - A.card) + max (1 - ((d : ℝ) - A.card)) 0 +
      (if X ⊆ A ∧ 1 ≤ (d : ℝ) - A.card then 1 else 0) - 4 := by
  unfold betaPtPlane1
  simp only [betaId_cap_true]
  exact betaPl_arith1 d A.card (X ⊆ A)

theorem betaPl_pt0 (d : ℕ) (X A : Finset BetaModelRow) :
    betaPtPlane0 d X A = ((d : ℝ) - A.card) + max (2 - ((d : ℝ) - A.card)) 0 +
      (if X ⊆ A ∧ 2 ≤ (d : ℝ) - A.card then 1 else 0) - 4 := by
  unfold betaPtPlane0
  simp only [betaId_cap_false]
  exact betaPl_arith0 d A.card (X ⊆ A)

/-! ### The value of a plane atom -/

theorem betaPl_val1 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ}
    (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) :
    betaIdxValR d π σ (.plane true X J j) I e =
      betaK d π I 1 - e j.castSucc +
        ∑ k, if X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k then I k else 0 := by
  rw [betaId_valR_plane1]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k) (fun k => max (1 - betaCR d π k) 0)
    (fun k => betaPtPlane1 d X (betaActiveAfter π k))
    (fun k => X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k) (-4) hF.I_sum
    (fun k => by rw [betaPl_pt1]; unfold betaCR; ring)
  rw [h]
  have h3 := hF.e_minus
  unfold betaK
  simp only [Nat.cast_one]
  linarith

theorem betaPl_val0 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ} {e : Fin 4 → ℝ}
    (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3) :
    betaIdxValR d π σ (.plane false X J j) I e =
      betaK d π I 2 - 1 / 2 - e j.castSucc +
        ∑ k, if X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k then I k else 0 := by
  rw [betaId_valR_plane0]
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have h := betaId_assemble I (fun k => betaCR d π k) (fun k => max (2 - betaCR d π k) 0)
    (fun k => betaPtPlane0 d X (betaActiveAfter π k))
    (fun k => X ⊆ betaActiveAfter π k ∧ 2 ≤ betaCR d π k) (-4) hF.I_sum
    (fun k => by rw [betaPl_pt0]; unfold betaCR; ring)
  rw [h]
  unfold betaK
  simp only [Nat.cast_ofNat]
  linarith

/-! ### The `K` identities -/

theorem betaPl_K2_K1 (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) :
    betaK d π I 2 + (∑ k, if 2 ≤ betaCR d π k then I k else 0) = betaK d π I 1 + ∑ k, I k := by
  unfold betaK
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold betaCR
  generalize ((betaActiveAfter π k).card) = a
  rcases le_or_gt (a + 2) d with h | h
  · have h' : (a : ℝ) + 2 ≤ d := by exact_mod_cast h
    rw [max_eq_right (by linarith), max_eq_right (by linarith), if_pos (by linarith)]
    (try ring)
  · have h' : (d : ℝ) ≤ a + 1 := by
      have : d ≤ a + 1 := by omega
      exact_mod_cast this
    rw [max_eq_left (by linarith), max_eq_left (by linarith), if_neg (by linarith)]
    (try ring)

theorem betaPl_K2_d2 {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : d = 2) :
    betaK d π I 2 = (e 0 + e 1 + e 2) - 3 / 2 := by
  have hm : ∑ k, I k * betaCR d π k = 7 / 2 - (e 0 + e 1 + e 2) := hF.mean
  have hs := hF.I_sum
  have : ∀ k, I k * max (((2 : ℕ) : ℝ) - betaCR d π k) 0 = I k * (2 - betaCR d π k) := by
    intro k
    rw [max_eq_left]
    · push_cast; rfl
    · unfold betaCR
      subst hd
      push_cast
      have : (0 : ℝ) ≤ ((betaActiveAfter π k).card : ℝ) := Nat.cast_nonneg _
      linarith
  unfold betaK
  rw [Finset.sum_congr rfl fun k _ => this k]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, hm]
  linarith

/-! ### The order facts on the sorted plus bounds -/

theorem betaPl_eorder {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaEs σ e 0 ≤ betaEs σ e 1 ∧ betaEs σ e 1 ≤ betaEs σ e 2 ∧
      betaEs σ e 0 + 1 / 2 ≤ betaEs σ e 2 ∧ betaEs σ e 2 ≤ 1 ∧
      (σ.head? = some 0 → betaEs σ e 1 ≤ 1 / 2) ∧
      (σ.getLast? = some 0 → betaEs σ e 0 + betaEs σ e 2 ≤ betaEs σ e 1 + 1 / 2) := by
  have hs := hF.sorted
  have hp := hF.plus
  have hpair := hF.e_pair
  have h0 := hF.e_zero
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hs <;>
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs <;>
    simp only [betaEs, betaEσ] <;>
    simp <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases hpair with h4 | h4 <;> (try simp at h1 h2 h3) <;>
    and_intros <;>
    first | linarith | (intro h; linarith) | skip

end

end CatalanCore.Uniform.Content.Generic.UR
