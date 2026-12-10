module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Real
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Closed
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Unfold

/-! # Beta B0: shared kit for the row-domination proofs (f2 and f1 rows)

* `betaB0_card_union`, `betaB0_meetRows`: the rank formula of a flat `rows X ∪ Y` against `rows A`;
* `betaB0Ys`, `betaB0_lawY`, `betaB0_rowsY`: the flat `rows X ∪ Y(i, m)` as `betaLab X (betaB0Ys σ i m)`;
* `betaB0_rank`, `betaB0_meetPrefix`, `betaB0_meetMinus`: rank and capacities of that flat;
* `betaB0RowVal`, `betaB0_f2_val`, `betaB0_f1_val`: the explicit value of an `f2`/`f1` row atom;
* `betaB0_sum_defect_nonneg`, `betaB0_ite_mul`, `betaB0_sum_split`: the sum-identity pattern.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0_card_union (X A : Finset BetaModelRow) :
    (X ∪ A).card = A.card + (X \ A).card := by
  rw [add_comm]; exact (Finset.card_sdiff_add_card X A).symm

/-- The covector label set `Y(i, m)` of an index: the first `i` plus labels, plus the minus label. -/
def betaB0Ys (σ : List (Fin 3)) (i : Fin 4) (m : Bool) : Finset (Fin 4) :=
  betaPfx σ i.val ∪ (if m then {3} else ∅)

theorem betaB0_lawY (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (i : Fin 4) (m : Bool) :
    betaLawY (betaSig d π σ) (i, m) = betaLab ∅ (betaB0Ys σ i m) := by
  have hp : betaCovectorPrefix (betaSig d π σ) i.val = betaLab ∅ (betaPfx σ i.val) :=
    betaCovectorPrefix_eq _ _
  unfold betaLawY betaB0Ys
  cases m
  · simp only [Bool.false_eq_true, ite_false, Finset.union_empty]
    exact hp
  · simp only [ite_true]
    rw [hp]
    ext x
    simp [betaLab, betaRowLabels, betaMinusLabel]

theorem betaB0_rowsY (X : Finset BetaModelRow) (Y : Finset (Fin 4)) :
    betaRowLabels X ∪ betaLab ∅ Y = betaLab X Y := by
  have : betaRowLabels X = betaLab X ∅ := by simp [betaLab]
  rw [this, betaLab_union]
  simp

/-- The flat of the `f2` index is `betaLab X (betaB0Ys σ i m)`. -/
theorem betaB0_f2flat (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (i : Fin 4) (m : Bool) :
    betaRowLabels X ∪ betaLawY (betaSig d π σ) (i, m) = betaLab X (betaB0Ys σ i m) := by
  rw [betaB0_lawY, betaB0_rowsY]

theorem betaB0_rank (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (Y : Finset (Fin 4)) :
    betaUniformRank (betaSig d π σ) (betaLab X Y) = min (X.card + Y.card) d := by
  unfold betaUniformRank; rw [betaLab_card]; rfl

/-- Rank formula of the flat `rows X ∪ Y` against `rows A`. -/
theorem betaB0_meetRows (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X A : Finset BetaModelRow)
    (Y : Finset (Fin 4)) :
    betaFlatMeet (betaSig d π σ) (betaLab X Y) (betaRowLabels A) =
      min (X.card + Y.card) d + min A.card d - min (A.card + (X \ A).card + Y.card) d := by
  have : betaRowLabels A = betaLab A ∅ := by simp [betaLab]
  rw [this, betaFlatMeet_lab]
  show min (X.card + Y.card) d + min (A.card + (∅ : Finset (Fin 4)).card) d -
    min ((X ∪ A).card + (Y ∪ ∅).card) d = _
  simp [betaB0_card_union]

/-- Capacity of the prefix of length `j + 1` (`j ≤ 2`); `σ` a plus order. -/
theorem betaB0_meetPrefix (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3))
    (hσ : σ ∈ betaPlusOrders) (X : Finset BetaModelRow) (Y : Finset (Fin 4)) (j : ℕ) (hj : j ≤ 3) :
    betaFlatMeet (betaSig d π σ) (betaLab X Y) (betaCovectorPrefix (betaSig d π σ) j) =
      min (X.card + Y.card) d + min (min j 3) d -
        min (X.card + (Y ∪ betaPfx σ j).card) d := by
  have hc : (betaPfx σ j).card = min j 3 := betaPfx_card σ hσ j (by omega)
  rw [betaCovectorPrefix_eq, betaFlatMeet_lab]
  show min (X.card + Y.card) d + min ((∅ : Finset BetaModelRow).card + (betaPfx σ j).card) d -
    min ((X ∪ ∅).card + (Y ∪ betaPfx σ j).card) d = _
  simp [hc]

/-- Capacity of the minus label. -/
theorem betaB0_meetMinus (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (X : Finset BetaModelRow)
    (Y : Finset (Fin 4)) :
    betaFlatMeet (betaSig d π σ) (betaLab X Y) {betaMinusLabel} =
      min (X.card + Y.card) d + min 1 d - min (X.card + (Y ∪ {3}).card) d := by
  rw [betaMinus_eq, betaFlatMeet_lab]
  show min (X.card + Y.card) d + min ((∅ : Finset BetaModelRow).card + ({3} : Finset (Fin 4)).card) d -
    min ((X ∪ ∅).card + (Y ∪ {3}).card) d = _
  simp

/-- The value of a row atom with data `(r, capA, capL, capM)`, explicit (this is `valR_rowAtom`
at the type `(d, π, σ)`; `capL`, `capM` are naturals, cast). -/
def betaB0RowVal (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ) : ℝ :=
  (-4 - (r : ℝ) + (capL 2 : ℝ) + (capM : ℝ)) +
    (∑ k, I k * (((d - (betaActiveAfter π k).card : ℕ) : ℝ) + (capA k : ℝ))) +
    ((e 0 + e 1 + e 2 + e 3) -
      ((capL 0 : ℝ) * betaEσ σ e 0 + ((capL 1 : ℝ) - capL 0) * betaEσ σ e 1 +
        ((capL 2 : ℝ) - capL 1) * betaEσ σ e 2) - (capM : ℝ) * e 3)

theorem betaB0_rowAtom_val (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ) :
    (betaRowAtom (betaSig d π σ) r capA capL capM).valR I e =
      betaB0RowVal d π σ I e r capA capL capM :=
  valR_rowAtom (betaSig d π σ) r capA capL capM I e

/-- Value of an `f2` row: rank `r`, capacities all read off the flat `U = rows X ∪ Y(i, m)`. -/
theorem betaB0_f2_val (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) :
    betaIdxValR d π σ (.f2 X i m) I e =
      betaB0RowVal d π σ I e (min (X.card + (betaB0Ys σ i m).card) d)
        (fun k => betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
          (betaRowLabels (betaActiveAfter π k)))
        (fun j => betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m))
          (betaCovectorPrefix (betaSig d π σ) (j.val + 1)))
        (betaFlatMeet (betaSig d π σ) (betaLab X (betaB0Ys σ i m)) {betaMinusLabel}) := by
  unfold betaIdxValR
  simp only [betaIdxAtom, betaLawF2Atom]
  rw [betaB0_rowAtom_val, betaB0_f2flat, betaB0_rank]
  rfl

/-- Value of an `f1` row (flats `rows X`, `Y(i, m)`, rank `r`; forced capacities `r + cap - s`). -/
theorem betaB0_f1_val (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (r : ℕ) :
    betaIdxValR d π σ (.f1 X i m r) I e =
      betaB0RowVal d π σ I e r
        (fun k => r + min (betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m)))
            (betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaRowLabels (betaActiveAfter π k)) +
              betaUniformRank (betaSig d π σ) (betaLawY (betaSig d π σ) (i, m)) - d) -
          betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m)))
        (fun j => r + betaFlatMeet (betaSig d π σ) (betaRowLabels X)
            (betaLawY (betaSig d π σ) (i, m) ∩ betaCovectorPrefix (betaSig d π σ) (j.val + 1)) -
          betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m)))
        (r + (if betaMinusLabel ∈ betaLawY (betaSig d π σ) (i, m) then
            betaFlatMeet (betaSig d π σ) (betaRowLabels X) {betaMinusLabel} else 0) -
          betaFlatMeet (betaSig d π σ) (betaRowLabels X) (betaLawY (betaSig d π σ) (i, m))) := by
  unfold betaIdxValR
  simp only [betaIdxAtom, betaLawF1Atom]
  rw [betaB0_rowAtom_val]
  rfl

/-! ### The sum-identity pattern -/

/-- A nonnegative-weight sum of nonnegative per-fibre defects is nonnegative. -/
theorem betaB0_sum_defect_nonneg {I : Fin 5 → ℝ} (hI : ∀ k, 0 ≤ I k) {g : Fin 5 → ℝ}
    (hg : ∀ k, 0 ≤ g k) : 0 ≤ ∑ k, I k * g k :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hI k) (hg k)

theorem betaB0_ite_mul (P : Prop) [Decidable P] (a : ℝ) :
    a * (if P then 1 else 0) = if P then a else 0 := by
  split_ifs <;> simp

/-- Splitting `Σ I (A + B - C)`. -/
theorem betaB0_sum_split (I A B C : Fin 5 → ℝ) :
    ∑ k, I k * (A k + B k - C k) = ∑ k, I k * A k + ∑ k, I k * B k - ∑ k, I k * C k := by
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Lift of a per-fibre integer inequality to the reals (casts pushed). -/
theorem betaB0_int_lift {z : ℤ} (h : 0 ≤ z) : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h

end

end CatalanCore.Uniform.Content.Generic.UR
