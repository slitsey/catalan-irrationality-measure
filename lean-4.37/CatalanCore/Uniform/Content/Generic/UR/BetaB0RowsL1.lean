module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsA
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsWit
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsLine0

/-! # Beta B0 rows: the cases `ℓ = 1`

With `|X| + z + 1 = d` the row part is `ρ = Σ_k I_k [A_k ⊆ X]` (the mass of `Q_X`).  The four cases
`(i, m) = (0,false), (0,true), (1,false), (1,true)` are bounded by `u - 1/2 ≤ 0` or by the retained
`ε = 0` line on a free witness covering `Q_X`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- Per-fibre facts of the row part at `ℓ = 1`. -/
theorem betaB0_l1_fibre (d : ℕ) (X A : Finset BetaModelRow) (z : ℕ) (hn : X.card + z + 1 = d) :
    0 ≤ max ((d : ℤ) - (A.card : ℤ) - ((X \ A).card : ℤ) - (z : ℤ)) 0 ∧
    max ((d : ℤ) - (A.card : ℤ) - ((X \ A).card : ℤ) - (z : ℤ)) 0 ≤ 1 ∧
    (max ((d : ℤ) - (A.card : ℤ) - ((X \ A).card : ℤ) - (z : ℤ)) 0 = 1 → A ⊆ X) := by
  have hu : (X ∪ A).card = A.card + (X \ A).card := betaB0_card_union X A
  have hX : X.card ≤ (X ∪ A).card := Finset.card_le_card Finset.subset_union_left
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · omega
  · intro h
    have h1 : (X ∪ A).card = X.card := by omega
    have : X ∪ A = X :=
      (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
    intro r hr
    have : r ∈ X ∪ A := Finset.mem_union_right _ hr
    simpa [*] using this

theorem betaB0_l1_rho_le {d : ℕ} {π : List (Fin 4)} {I : Fin 5 → ℝ} (hI : ∀ k, 0 ≤ I k)
    (hs : ∑ k, I k = 1) (X : Finset BetaModelRow) (z : ℕ) (hn : X.card + z + 1 = d) :
    betaB0Rho d π I z (fun k => (X \ betaActiveAfter π k).card) ≤ 1 := by
  unfold betaB0Rho
  calc _ ≤ ∑ k, I k * 1 := Finset.sum_le_sum fun k _ => by
        refine mul_le_mul_of_nonneg_left ?_ (hI k)
        have := (betaB0_l1_fibre d X (betaActiveAfter π k) z hn).2.1
        exact_mod_cast this
    _ = 1 := by simp [hs]

/-- Either the row part vanishes, or a retained free witness covers `Q_X`. -/
theorem betaB0_l1_wit {d : ℕ} {π : List (Fin 4)} {σ : List (Fin 3)} {I : Fin 5 → ℝ}
    {e : Fin 4 → ℝ} (hF : BetaFeas d π σ I e) (X : Finset BetaModelRow) (z : ℕ)
    (hn : X.card + z + 1 = d) :
    betaB0Rho d π I z (fun k => (X \ betaActiveAfter π k).card) = 0 ∨
    ∃ w ∈ betaB0Wit (betaB0FreeL (betaB0Sig d π σ)) (6 - X.card),
      betaB0Rho d π I z (fun k => (X \ betaActiveAfter π k).card) ≤
        (∑ k, I k * betaB0PtLine0 d w.toFinset (betaActiveAfter π k)) + 1 := by
  by_cases hex : ∃ k : Fin 5, betaActiveAfter π k ⊆ X
  swap
  · left
    unfold betaB0Rho
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := betaB0_l1_fibre d X (betaActiveAfter π k) z hn
    have hk : ¬ (betaActiveAfter π k ⊆ X) := fun hk => hex ⟨k, hk⟩
    have : max ((d : ℤ) - (betaActiveAfter π k).card - ((X \ betaActiveAfter π k).card : ℤ) -
        (z : ℤ)) 0 = 0 := by
      have h1 := h.2.1
      have h2 := h.1
      have h3 := h.2.2
      by_contra hne
      exact hk (h3 (by omega))
    rw [this]; simp
  · right
    obtain ⟨k0, hk0⟩ := hex
    let s : Fin 5 → List BetaModelRow := fun k => betaB0Diff betaB0Rows (betaB0Active π k)
    have hs : ∀ k, (s k).toFinset = betaModelRows \ betaActiveAfter π k := by
      intro k
      simp only [s, betaB0Diff_eq, betaB0Rows_toFinset, betaB0Active_eq]
    have hlist : List.ofFn s = betaB0FreeL (betaB0Sig d π σ) := rfl
    have hY : (betaModelRows \ X).card = 6 - X.card := betaModelRows_compl_card X
    obtain ⟨w, hw, hwk⟩ := betaB0_wit_exists s (betaModelRows \ X)
      (fun a b c hab hbc ha hc => by
        rw [hs] at ha hc ⊢
        exact betaActive_convex_free π _ hab hbc ha hc)
      ⟨k0, by
        rw [hs]
        intro r hr
        have h1 := Finset.mem_sdiff.mp hr
        exact Finset.mem_sdiff.mpr ⟨h1.1, fun h => h1.2 (hk0 h)⟩⟩
    rw [hY, hlist] at hw
    refine ⟨w, hw, ?_⟩
    unfold betaB0Rho
    have hpt : ∀ k, I k * ((max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) -
        ((X \ betaActiveAfter π k).card : ℤ) - (z : ℤ)) 0 : ℤ) : ℝ) ≤
        I k * (betaB0PtLine0 d w.toFinset (betaActiveAfter π k) + 1) := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (hF.I_nonneg k)
      have h := betaB0_l1_fibre d X (betaActiveAfter π k) z hn
      unfold betaB0PtLine0
      rcases (by omega : max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) -
          ((X \ betaActiveAfter π k).card : ℤ) - (z : ℤ)) 0 = 0 ∨
          max ((d : ℤ) - ((betaActiveAfter π k).card : ℤ) -
          ((X \ betaActiveAfter π k).card : ℤ) - (z : ℤ)) 0 = 1) with h0 | h1
      · rw [h0]
        have : (0 : ℝ) ≤ ((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ ((if w.toFinset ⊆ betaModelRows \ betaActiveAfter π k ∨
          min 3 (d - ((betaActiveAfter π k).card + 1)) = 3 then 1 else 0 : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        simp only [Int.cast_zero]
        linarith
      · rw [h1]
        have hA := h.2.2 h1
        have hsub : w.toFinset ⊆ betaModelRows \ betaActiveAfter π k := by
          have := hwk k (by
            rw [hs]
            intro r hr
            have h1 := Finset.mem_sdiff.mp hr
            exact Finset.mem_sdiff.mpr ⟨h1.1, fun h => h1.2 (hA h)⟩)
          rwa [hs] at this
        have : (0 : ℝ) ≤ ((d - ((betaActiveAfter π k).card + 4) : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [if_pos (Or.inl hsub)]
        push_cast
        linarith
    calc _ ≤ ∑ k, I k * (betaB0PtLine0 d w.toFinset (betaActiveAfter π k) + 1) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = _ := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hF.I_sum]

end

end CatalanCore.Uniform.Content.Generic.UR
