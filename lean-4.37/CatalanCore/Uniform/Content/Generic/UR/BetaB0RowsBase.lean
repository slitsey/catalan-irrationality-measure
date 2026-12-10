module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowKit
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsFacts

/-! # Beta B0 rows: the explicit value of an `f2` row

For `t = |X| + i + m < d` the value of `f2 X i m` is `ρ + κ`, with
`ρ = Σ_k I_k (c_k - x_k - z)_+` (`c_k = d - |A_k|`, `x_k = |X \ A_k|`, `z = i + m`) and `κ` the
affine part in the ordered plus bounds, determined by the four capacities
`L_j = max (min i (j+1)) (j+1 - ℓ)`, `M = m`, `ℓ = d - t`.  For `t ≥ d` the value is `0`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- `0/1` of a Boolean. -/
def betaB0B (m : Bool) : ℕ := if m then 1 else 0

/-- The row part `Σ_k I_k (c_k - x_k - z)_+`. -/
def betaB0Rho (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) (z : ℕ) (x : Fin 5 → ℕ) : ℝ :=
  ∑ k, I k * ((max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) - (x k : ℤ) - (z : ℤ)) 0 : ℤ) : ℝ)

/-- The affine part, from the capacities `L₀ L₁ L₂` (plus) and `M` (minus). -/
def betaB0Kap (σ : List (Fin 3)) (e : Fin 4 → ℝ) (L0 L1 L2 M : ℕ) : ℝ :=
  -4 + (L2 : ℝ) + (M : ℝ) + (e 0 + e 1 + e 2 + e 3) -
    ((L0 : ℝ) * betaEσ σ e 0 + ((L1 : ℝ) - L0) * betaEσ σ e 1 + ((L2 : ℝ) - L1) * betaEσ σ e 2) -
    (M : ℝ) * e 3

theorem betaB0_Ys_card : ∀ σ ∈ betaPlusOrders, ∀ (i : Fin 4) (m : Bool),
    (betaB0Ys σ i m).card = i.val + betaB0B m ∧
    (betaB0Ys σ i m ∪ {3}).card = i.val + 1 ∧
    ∀ r : Fin 4, (betaB0Ys σ i m ∪ betaPfx σ r.val).card = max i.val r.val + betaB0B m := by
  decide

/-- The value of an `f2` row of rank below `d`. -/
theorem betaB0_f2_val_lt {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (m : Bool) (ht : X.card + (i.val + betaB0B m) < d) :
    betaIdxValR d π σ (.f2 X i m) I e =
      betaB0Rho d π I (i.val + betaB0B m) (fun k => (X \ betaActiveAfter π k).card) +
      betaB0Kap σ e (max (min i.val 1) (1 - (d - (X.card + (i.val + betaB0B m)))))
        (max (min i.val 2) (2 - (d - (X.card + (i.val + betaB0B m)))))
        (max (min i.val 3) (3 - (d - (X.card + (i.val + betaB0B m))))) (betaB0B m) := by
  obtain ⟨hc, hc2, hc3⟩ := betaB0_Ys_card σ hF.plus i m
  have hA : ∀ k, betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaRowLabels (betaActiveAfter π k)) =
      min (X.card + (i.val + betaB0B m)) d + min (betaActiveAfter π k).card d -
        min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card +
          (i.val + betaB0B m)) d := by
    intro k; rw [betaB0_meetRows, hc]
  have hL : ∀ j : Fin 3, betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) (j.val + 1)) =
      max (min i.val (j.val + 1)) ((j.val + 1) - (d - (X.card + (i.val + betaB0B m)))) := by
    intro j
    rw [betaB0_meetPrefix d π σ hF.plus X _ (j.val + 1) (by omega)]
    have h3 := hc3 ⟨j.val + 1, by omega⟩
    simp only at h3
    rw [h3, hc]
    have := j.isLt
    omega
  have hL1 : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) 1) =
      max (min i.val 1) (1 - (d - (X.card + (i.val + betaB0B m)))) := hL 0
  have hL2 : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) 2) =
      max (min i.val 2) (2 - (d - (X.card + (i.val + betaB0B m)))) := hL 1
  have hL3 : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) 3) =
      max (min i.val 3) (3 - (d - (X.card + (i.val + betaB0B m)))) := hL 2
  have hM : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m)) {betaMinusLabel} =
      betaB0B m := by
    rw [betaB0_meetMinus, hc, hc2]
    cases m <;> simp only [betaB0B] at ht ⊢ <;> simp <;> omega
  have hr : min (X.card + (betaB0Ys σ i m).card) d = X.card + (i.val + betaB0B m) := by
    rw [hc]; omega
  have hpt : ∀ k, (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
      ((min (X.card + (i.val + betaB0B m)) d + min (betaActiveAfter π k).card d -
        min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card +
          (i.val + betaB0B m)) d : ℕ) : ℝ)) =
      ((X.card + (i.val + betaB0B m) : ℕ) : ℝ) +
        ((max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) -
          ((X \ betaActiveAfter π k).card : ℤ) - ((i.val + betaB0B m : ℕ) : ℤ)) 0 : ℤ) : ℝ) := by
    intro k
    have hx : (X \ betaActiveAfter π k).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
    have hz : (((d - (betaActiveAfter π k).card : ℕ) +
      (min (X.card + (i.val + betaB0B m)) d + min (betaActiveAfter π k).card d -
        min ((betaActiveAfter π k).card + (X \ betaActiveAfter π k).card +
          (i.val + betaB0B m)) d : ℕ) : ℕ) : ℤ) =
      ((X.card + (i.val + betaB0B m) : ℕ) : ℤ) +
        max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) -
          ((X \ betaActiveAfter π k).card : ℤ) - ((i.val + betaB0B m : ℕ) : ℤ)) 0 := by
      omega
    have := congrArg (Int.cast : ℤ → ℝ) hz
    push_cast at this ⊢
    linarith
  rw [betaB0_f2_val, betaB0RowVal]
  simp only [hA, hL1, hL2, hL3, hM, hr, hpt, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, zero_add]
  have hsum : ∑ k, I k * (((X.card + (i.val + betaB0B m) : ℕ) : ℝ) +
      ((max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) -
          ((X \ betaActiveAfter π k).card : ℤ) - ((i.val + betaB0B m : ℕ) : ℤ)) 0 : ℤ) : ℝ)) =
      ((X.card + (i.val + betaB0B m) : ℕ) : ℝ) +
        betaB0Rho d π I (i.val + betaB0B m) (fun k => (X \ betaActiveAfter π k).card) := by
    unfold betaB0Rho
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hF.I_sum]
    ring
  rw [hsum]
  unfold betaB0Kap
  have h3 := hF.e_minus
  simp only [h3]
  push_cast
  ring

/-- BP2: the value of an `f2` row of rank `d` is `0`. -/
theorem betaB0_f2_val_ge {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (X : Finset BetaModelRow) (i : Fin 4)
    (m : Bool) (ht : d ≤ X.card + (i.val + betaB0B m)) :
    betaIdxValR d π σ (.f2 X i m) I e = 0 := by
  obtain ⟨hc, hc2, hc3⟩ := betaB0_Ys_card σ hF.plus i m
  obtain ⟨-, -, hsum3, -⟩ := betaB0_Es_facts hF
  have hA : ∀ k, betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaRowLabels (betaActiveAfter π k)) = min (betaActiveAfter π k).card d := by
    intro k
    rw [betaB0_meetRows, hc]
    have hx : X.card ≤ (betaActiveAfter π k).card + (X \ betaActiveAfter π k).card := by
      rw [← betaB0_card_union]; exact Finset.card_le_card Finset.subset_union_left
    omega
  have hL : ∀ j : Fin 3, betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) (j.val + 1)) = j.val + 1 := by
    intro j
    rw [betaB0_meetPrefix d π σ hF.plus X _ (j.val + 1) (by omega)]
    have h3 := hc3 ⟨j.val + 1, by omega⟩
    simp only at h3
    rw [h3, hc]
    have := j.isLt
    omega
  have hL1 : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) 1) = 1 := hL 0
  have hL2 : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) 2) = 2 := hL 1
  have hL3 : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
      (betaCovectorPrefix (betaSig d π σ) 3) = 3 := hL 2
  have hM : betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m)) {betaMinusLabel} = 1 := by
    rw [betaB0_meetMinus, hc, hc2]
    cases m <;> simp [betaB0B] at ht ⊢ <;> omega
  have hr : min (X.card + (betaB0Ys σ i m).card) d = d := by
    rw [hc]; omega
  have hpt : ∀ k, (((d - (betaActiveAfter π k).card : ℕ) : ℝ) +
      ((min (betaActiveAfter π k).card d : ℕ) : ℝ)) = (d : ℝ) := by
    intro k
    have : (d - (betaActiveAfter π k).card) + min (betaActiveAfter π k).card d = d := by omega
    exact_mod_cast this
  rw [betaB0_f2_val, betaB0RowVal]
  simp only [hA, hL1, hL2, hL3, hM, hr, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    zero_add, hpt]
  have hsum : ∑ k, I k * (d : ℝ) = d := by
    rw [← Finset.sum_mul, hF.I_sum]; ring
  rw [hsum]
  have h3 := hF.e_minus
  simp only [h3]
  push_cast
  linarith

/-- The `full` row: `Σ I (c)_+ - 4 + e₀ + e₁ + e₂ + e₃`. -/
theorem betaB0_full_val {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (_hF : BetaFeas d π σ I e) :
    betaIdxValR d π σ .full I e =
      betaB0Rho d π I 0 (fun _ => 0) + betaB0Kap σ e 0 0 0 0 := by
  unfold betaIdxValR
  simp only [betaIdxAtom]
  rw [betaB0_rowAtom_val, betaB0RowVal]
  have hpt : ∀ k : Fin 5, (((d - (betaActiveAfter π k).card : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) =
      ((max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) 0 : ℤ) : ℝ) := by
    intro k
    have : (((d - (betaActiveAfter π k).card : ℕ) : ℕ) : ℤ) =
        max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) - ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) 0 := by
      omega
    have h2 := congrArg (Int.cast : ℤ → ℝ) this
    push_cast at h2 ⊢
    linarith
  unfold betaB0Rho betaB0Kap
  simp only [hpt]
  simp
  ring

/-- A pure covector row (`X = ∅`) of rank below `d`: `ρ_z + κ(min i r, m)`. -/
theorem betaB0_pure_val {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (hd : 4 ≤ d) (i : Fin 4) (m : Bool)
    (ht : i.val + betaB0B m < d) :
    betaIdxValR d π σ (.f2 ∅ i m) I e =
      betaB0Rho d π I (i.val + betaB0B m) (fun _ => 0) +
      betaB0Kap σ e (min i.val 1) (min i.val 2) (min i.val 3) (betaB0B m) := by
  have h := betaB0_f2_val_lt hF hd ∅ i m (by simpa using ht)
  rw [h]
  have hm : betaB0B m ≤ 1 := by cases m <;> simp [betaB0B]
  have hi := i.isLt
  simp only [Finset.card_empty, zero_add, Finset.empty_sdiff]
  have c1 : max (min i.val 1) (1 - (d - (i.val + betaB0B m))) = min i.val 1 := by omega
  have c2 : max (min i.val 2) (2 - (d - (i.val + betaB0B m))) = min i.val 2 := by omega
  have c3 : max (min i.val 3) (3 - (d - (i.val + betaB0B m))) = min i.val 3 := by omega
  rw [c1, c2, c3]

/-- The row part is monotone in the `x` data. -/
theorem betaB0_rho_mono {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (hI : ∀ k, 0 ≤ I k) (z : ℕ)
    {x y : Fin 5 → ℕ} (h : ∀ k, y k ≤ x k) :
    betaB0Rho d π I z x ≤ betaB0Rho d π I z y := by
  unfold betaB0Rho
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hI k)
  have := h k
  exact_mod_cast max_le_max (by omega) le_rfl

end

end CatalanCore.Uniform.Content.Generic.UR
