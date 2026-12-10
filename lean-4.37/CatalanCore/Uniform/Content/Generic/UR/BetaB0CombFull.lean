module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowKit
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0IdComb

/-! # Beta B0 domination: the combined full atoms and the combined minus atom (BB-62)

* `combFull true` has the value of the full row `R₀`;
* `combFull false` has value `K₁ - 1/2 ≤ R₁ = K₁ - u` (`u ≤ 1/2`), `R₁` the pure row at `d ≥ 4`
  and the plane `P1j1` at `d ≤ 3`;
* `combMinus` has value `K₃ - u - v - w ≤ R₃` at `d ≥ 4` (`w ≥ 1/2`) and `-1/2 ≤ 0` at `d ≤ 3`.

The only peer fact used is `BetaB0IdPure` (the value of the pure rows), an explicit hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-! ### Sorted plus bounds -/

theorem betaB0Comb_le_of_or {x y : ℝ} {P : Prop} (h : x < y ∨ (x = y ∧ P)) : x ≤ y := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem betaB0Comb_sorted {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) :
    betaEs σ e 0 + betaEs σ e 1 + betaEs σ e 2 = e 0 + e 1 + e 2 ∧
      betaEs σ e 0 ≤ 1 / 2 ∧ 1 / 2 ≤ betaEs σ e 2 := by
  have hsum := betaId_Es_sum hF.plus e
  refine ⟨hsum, ?_⟩
  have hs := hF.sorted
  have hp := hF.plus
  have hpair := hF.e_pair
  have c0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
  have c1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
  have c2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  simp only [betaPlusOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hs <;>
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := hs <;>
    replace h1 := betaB0Comb_le_of_or h1 <;>
    replace h2 := betaB0Comb_le_of_or h2 <;>
    replace h3 := betaB0Comb_le_of_or h3 <;>
    simp only [c0, c1, c2] at h1 h2 h3 <;>
    simp only [betaEs, betaEσ] <;>
    simp <;>
    rcases hpair with h4 | h4 <;> constructor <;> linarith

/-! ### Values -/

theorem betaB0Comb_valFull (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) :
    betaIdxValR d π σ .full I e =
      -4 + ∑ k, I k * (((d - (betaActiveAfter π k).card : ℕ) : ℝ)) + (e 0 + e 1 + e 2 + e 3) := by
  unfold betaIdxValR
  simp only [betaIdxAtom]
  rw [betaB0_rowAtom_val]
  unfold betaB0RowVal
  simp

theorem betaB0Comb_valTrue (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) :
    betaIdxValR d π σ (.combFull true) I e =
      (∑ k, I k * (((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        ((min 3 (d - (betaActiveAfter π k).card) : ℕ) : ℝ) +
        (if (betaActiveAfter π k).card + 4 ≤ d then 1 else 0) - 4)) + (e 0 + e 1 + e 2 + e 3) := by
  unfold betaIdxValR betaIdxAtom betaLawCombFullAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [betaSig, betaCombPlusCapacity_eq]
  · simp [Fin.sum_univ_four, betaLawCombFullWeights]

theorem betaB0Comb_valFalse (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) :
    betaIdxValR d π σ (.combFull false) I e =
      (∑ k, I k * (((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        ((min 3 (d - ((betaActiveAfter π k).card + 1)) : ℕ) : ℝ) - 3)) + (e 0 + e 1 + e 2) := by
  unfold betaIdxValR betaIdxAtom betaLawCombFullAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [betaSig, betaCombPlusCapacity_eq]
  · simp [Fin.sum_univ_four, betaLawCombFullWeights]

theorem betaB0Comb_valMinus (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) :
    betaIdxValR d π σ .combMinus I e =
      (∑ k, I k * (((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        (if (betaActiveAfter π k).card + 4 ≤ d then 1 else 0) - 1)) + e 3 := by
  unfold betaIdxValR betaIdxAtom betaLawCombMinusAtom
  rw [valR_combAtom]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [betaSig]
  · simp

/-! ### Pointwise identities -/

theorem betaB0Comb_ptTrue (d a : ℕ) :
    ((d - (a + 4) : ℕ) : ℝ) + ((min 3 (d - a) : ℕ) : ℝ) + (if a + 4 ≤ d then 1 else 0) - 4 =
      ((d - a : ℕ) : ℝ) - 4 := by
  have h : (d - (a + 4)) + min 3 (d - a) + (if a + 4 ≤ d then 1 else 0) = d - a := by
    split_ifs <;> omega
  have h2 := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h2 ⊢
  linarith

theorem betaB0Comb_ptFalse (d a : ℕ) :
    ((d - (a + 4) : ℕ) : ℝ) + ((min 3 (d - (a + 1)) : ℕ) : ℝ) - 3 =
      ((d : ℝ) - a) + max (1 - ((d : ℝ) - a)) 0 - 4 := by
  have key : ((d - (a + 4) : ℕ) : ℤ) + ((min 3 (d - (a + 1)) : ℕ) : ℤ) - 3 =
      ((d : ℤ) - a) + max (1 - ((d : ℤ) - a)) 0 - 4 := by omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (1 - ((d : ℝ) - a)) 0 = (((max (1 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaB0Comb_ptMinus (d a : ℕ) :
    ((d - (a + 4) : ℕ) : ℝ) + (if a + 4 ≤ d then 1 else 0) - 1 =
      ((d : ℝ) - a) + max (3 - ((d : ℝ) - a)) 0 - 4 := by
  have key : ((d - (a + 4) : ℕ) : ℤ) + (if a + 4 ≤ d then 1 else 0) - 1 =
      ((d : ℤ) - a) + max (3 - ((d : ℤ) - a)) 0 - 4 := by
    split_ifs <;> omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) key
  have h3 : max (3 - ((d : ℝ) - a)) 0 = (((max (3 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  push_cast at h2 ⊢
  linarith

theorem betaB0Comb_ptPlane (d a : ℕ) (X A : Finset BetaModelRow) (hX : X.card = d)
    (hA : A.card = a) :
    betaPtPlane1 d X A = ((d : ℝ) - a) + max (1 - ((d : ℝ) - a)) 0 - 4 := by
  have hP : X ⊆ A → d ≤ a := fun h => hX ▸ hA ▸ Finset.card_le_card h
  unfold betaPtPlane1
  rw [hA]
  have hc : betaCombPlusCapacity d true A = min 3 (d - a) := by
    rw [betaCombPlusCapacity_eq, hA]; simp
  rw [hc]
  have h3 : max (1 - ((d : ℝ) - a)) 0 = (((max (1 - ((d : ℤ) - a)) 0 : ℤ)) : ℝ) := by
    push_cast; rfl
  rw [h3]
  by_cases hp : X ⊆ A
  · have := hP hp
    have key : ((d - (a + 4) : ℕ) : ℤ) + (min 3 (d - a) : ℕ) + (if a + 4 ≤ d then 1 else 0) - 3 =
        ((d : ℤ) - a) + max (1 - ((d : ℤ) - a)) 0 - 4 := by split_ifs <;> omega
    have h2 := congrArg (Int.cast : ℤ → ℝ) key
    simp only [hp, true_or, ite_true]
    push_cast at h2 ⊢
    linarith
  · have key : ((d - (a + 4) : ℕ) : ℤ) + ((if min 3 (d - a) = 0 then min 3 (d - a)
        else min 3 (d - a) - 1 : ℕ) : ℤ) + (if a + 4 ≤ d then 1 else 0) - 3 =
        ((d : ℤ) - a) + max (1 - ((d : ℤ) - a)) 0 - 4 := by split_ifs <;> omega
    have h2 := congrArg (Int.cast : ℤ → ℝ) key
    simp only [hp, false_or]
    push_cast at h2 ⊢
    linarith

/-! ### Domination -/

theorem betaB0Comb_le_max {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} {b : BetaB0Idx} {x : ℝ} (hb : b ∈ betaB0Idx (betaB0Sig d π σ))
    (h : x ≤ betaIdxValR d π σ (b.toIdx σ) I e) : x ≤ betaB0Max d π σ I e :=
  h.trans (le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) hb)

/-- The fibre sum of `c + (r - c)_+ - 4` in terms of `K_r`. -/
theorem betaB0Comb_sumK {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (hI : ∑ k, I k = 1)
    (r : ℕ) (t : Fin 5 → ℝ)
    (ht : ∀ k, t k = ((d : ℝ) - (betaActiveAfter π k).card) +
      max ((r : ℝ) - ((d : ℝ) - (betaActiveAfter π k).card)) 0 - 4) :
    ∑ k, I k * t k = (∑ k, I k * ((d : ℝ) - (betaActiveAfter π k).card)) + betaK d π I r - 4 := by
  have := betaId_assemble' I (fun k => (d : ℝ) - (betaActiveAfter π k).card)
    (fun k => max ((r : ℝ) - ((d : ℝ) - (betaActiveAfter π k).card)) 0) t (-4) hI
    (fun k => by rw [ht k]; ring)
  rw [this]
  unfold betaK betaCR
  ring

theorem betaB0DomCombFull_true : BetaB0Dom (.combFull true) := by
  intro d π σ I e hF _
  have hI := hF.I_sum
  refine betaB0Comb_le_max (b := .full) (by unfold betaB0Idx; exact List.mem_cons_self) ?_
  show _ ≤ betaIdxValR d π σ .full I e
  rw [betaB0Comb_valTrue, betaB0Comb_valFull]
  have : ∑ k, I k * (((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        ((min 3 (d - (betaActiveAfter π k).card) : ℕ) : ℝ) +
        (if (betaActiveAfter π k).card + 4 ≤ d then 1 else 0) - 4) =
      ∑ k, I k * (((d - (betaActiveAfter π k).card : ℕ) : ℝ)) - 4 := by
    simp only [betaB0Comb_ptTrue, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hI, one_mul]
  rw [this]
  apply le_of_eq
  ring

theorem betaB0DomCombFull_false (hPure : BetaB0IdPure) : BetaB0Dom (.combFull false) := by
  intro d π σ I e hF _
  have hI := hF.I_sum
  obtain ⟨hS, hu, hw⟩ := betaB0Comb_sorted hF
  have hmean := hF.mean
  have hdim := hF.dim
  have e3 := hF.e_minus
  rw [betaB0Comb_valFalse]
  have hsum := betaB0Comb_sumK (d := d) (π := π) hI 1
    (fun k => ((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        ((min 3 (d - ((betaActiveAfter π k).card + 1)) : ℕ) : ℝ) - 3)
    (fun k => by rw [betaB0Comb_ptFalse]; simp)
  rw [hsum]
  by_cases hd : 4 ≤ d
  · refine betaB0Comb_le_max (b := .f2 [] 1 false)
      (by simp [betaB0Idx, betaB0Pure, betaB0Sig, hd]) ?_
    have R1 : betaIdxValR d π σ (.f2 ∅ 1 false) I e = betaK d π I 1 - betaEs σ e 0 := by
      have := hPure d π σ I e hF hd 1 false
      simpa using this
    have h1 : betaIdxValR d π σ ((BetaB0Idx.f2 [] 1 false).toIdx σ) I e =
        betaIdxValR d π σ (.f2 ∅ 1 false) I e := by simp [BetaB0Idx.toIdx]
    rw [h1, R1]
    linarith
  · have hd3 : d ≤ 3 := by omega
    have hXc : (betaB0Rows.take d).toFinset.card = d := by
      have h2 := hdim.1
      interval_cases d <;> decide
    refine betaB0Comb_le_max (b := .plane true (betaB0Rows.take d) 0)
      (by simp [betaB0Idx, betaB0Pure, betaB0Sig, hd]) ?_
    have h1 : betaIdxValR d π σ ((BetaB0Idx.plane true (betaB0Rows.take d) 0).toIdx σ) I e =
        betaIdxValR d π σ (.plane true (betaB0Rows.take d).toFinset (σ.take 1).toFinset
          (σ[0]?.getD 0)) I e := rfl
    rw [h1, betaId_valR_plane1]
    have hsum2 := betaB0Comb_sumK (d := d) (π := π) hI 1
      (fun k => betaPtPlane1 d (betaB0Rows.take d).toFinset (betaActiveAfter π k))
      (fun k => by rw [betaB0Comb_ptPlane d _ _ _ hXc rfl]; simp)
    rw [hsum2]
    have hu' : e ((σ[0]?.getD 0).castSucc) = betaEs σ e 0 := rfl
    rw [hu']
    linarith

theorem betaB0DomCombFull_of (hPure : BetaB0IdPure) : BetaB0DomCombFull := by
  intro ε
  cases ε
  · exact betaB0DomCombFull_false hPure
  · exact betaB0DomCombFull_true

theorem betaB0DomCombMinus_of (hPure : BetaB0IdPure) : BetaB0DomCombMinus := by
  intro d π σ I e hF _
  have hI := hF.I_sum
  obtain ⟨hS, hu, hw⟩ := betaB0Comb_sorted hF
  have hmean := hF.mean
  have hdim := hF.dim
  have e3 := hF.e_minus
  rw [betaB0Comb_valMinus]
  by_cases hd : 4 ≤ d
  · have hsum := betaB0Comb_sumK (d := d) (π := π) hI 3
      (fun k => ((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        (if (betaActiveAfter π k).card + 4 ≤ d then 1 else 0) - 1)
      (fun k => by rw [betaB0Comb_ptMinus]; simp)
    rw [hsum]
    refine betaB0Comb_le_max (b := .f2 [] 2 true)
      (by simp [betaB0Idx, betaB0Pure, betaB0Sig, hd]) ?_
    have R3 : betaIdxValR d π σ (.f2 ∅ 2 true) I e =
        betaK d π I 3 - (betaEs σ e 0 + betaEs σ e 1) - 1 / 2 := by
      have := hPure d π σ I e hF hd 2 true
      simp [Finset.sum_range_succ] at this
      norm_num at this
      linarith
    have h1 : betaIdxValR d π σ ((BetaB0Idx.f2 [] 2 true).toIdx σ) I e =
        betaIdxValR d π σ (.f2 ∅ 2 true) I e := by simp [BetaB0Idx.toIdx]
    rw [h1, R3]
    linarith
  · have hd3 : (d : ℝ) ≤ 3 := by exact_mod_cast (by omega : d ≤ 3)
    have hk : ∀ k, ((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) +
        (if (betaActiveAfter π k).card + 4 ≤ d then 1 else 0) - 1 = -1 := by
      intro k
      rw [betaB0Comb_ptMinus, max_eq_left]
      · ring
      · have : (0 : ℝ) ≤ (betaActiveAfter π k).card := Nat.cast_nonneg _
        linarith
    simp only [hk, mul_neg, mul_one, Finset.sum_neg_distrib, hI]
    have := maxR_nonneg (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e)
      (betaB0Idx (betaB0Sig d π σ))
    unfold betaB0Max
    linarith

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaB0DomCombFull_of
#print axioms CatalanCore.Uniform.Content.Generic.UR.betaB0DomCombMinus_of
