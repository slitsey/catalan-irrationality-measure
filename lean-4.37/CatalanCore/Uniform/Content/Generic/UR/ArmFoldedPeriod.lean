module

public import CatalanCore.Uniform.Content.Generic.UR.ArmPhysicalPole
public import CatalanCore.Uniform.Content.Generic.UR.LownerOrdinaryLocalSound
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaResidueNodes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

/-- A cut encoded by a signed floor and a fractional position has precisely
the label bound used by the counted window, including negative head floors. -/
theorem armFolded_label_lt (q w : ℚ) (j : ℕ)
    (hw₀ : 0 < w) (hw₁ : w < 1) (haway : w ≠ q - (⌊q⌋ : ℤ)) :
    (j : ℚ) + w < q ↔
      j < (⌊q⌋ + if q - (⌊q⌋ : ℤ) < w then 0 else 1).toNat := by
  let k := ⌊q⌋
  let f : ℚ := q - (k : ℤ)
  have hf₀ : 0 ≤ f := sub_nonneg.mpr (Int.floor_le q)
  have hf₁ : f < 1 := sub_lt_iff_lt_add.mpr (by
    simpa only [add_comm] using Int.lt_floor_add_one q)
  have he : q = (k : ℤ) + f := by dsimp [f]; ring
  change (j : ℚ) + w < q ↔ j < (k + if f < w then 0 else 1).toNat
  rw [he]
  by_cases h : f < w
  · simp only [if_pos h, add_zero]
    have hz : (j < k.toNat) ↔ (j : ℤ) < k := by omega
    rw [hz]
    constructor
    · intro ht
      by_contra! hge
      have hge' : (k : ℚ) ≤ (j : ℚ) := by exact_mod_cast hge
      linarith only [hge', ht, h]
    · intro ht
      have hstep : (j : ℚ) + 1 ≤ (k : ℚ) := by
        exact_mod_cast (show (j : ℤ) + 1 ≤ k by omega)
      linarith only [hstep, hw₁, hf₀]
  · simp only [if_neg h]
    have hlt : w < f := lt_of_le_of_ne (le_of_not_gt h) haway
    have hz : (j < (k + 1).toNat) ↔ (j : ℤ) ≤ k := by omega
    rw [hz]
    constructor
    · intro ht
      by_contra! hge
      have hstep : (k : ℚ) + 1 ≤ (j : ℚ) := by
        exact_mod_cast (show k + 1 ≤ (j : ℤ) by omega)
      linarith only [hstep, ht, hw₀, hf₁]
    · intro ht
      have ht' : (j : ℚ) ≤ (k : ℚ) := by exact_mod_cast ht
      linarith only [ht', hlt]

/-- A translated head contributes exactly the initial integer periods
selected by the window's signed floor and cut order. -/
theorem armFolded_period_lt (q w : ℚ) (i j : ℕ)
    (hw₀ : 0 < w) (hw₁ : w < 1) :
    q + (i : ℚ) < (j : ℚ) + w ↔
      i < ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < w then 1 else 0).toNat := by
  let k := ⌊q⌋
  let f : ℚ := q - (k : ℤ)
  have hf₀ : 0 ≤ f := sub_nonneg.mpr (Int.floor_le q)
  have hf₁ : f < 1 := sub_lt_iff_lt_add.mpr (by
    simpa only [add_comm] using Int.lt_floor_add_one q)
  have he : q = (k : ℤ) + f := by dsimp [f]; ring
  change q + (i : ℚ) < (j : ℚ) + w ↔ i < ((j : ℤ) - k + if f < w then 1 else 0).toNat
  rw [he]
  by_cases h : f < w
  · simp only [if_pos h]
    have hz : (i < ((j : ℤ) - k + 1).toNat) ↔ k + (i : ℤ) ≤ (j : ℤ) := by omega
    rw [hz]
    constructor
    · intro ht
      by_contra! hge
      have hstep : (j : ℚ) + 1 ≤ (k : ℚ) + i := by
        exact_mod_cast (show (j : ℤ) + 1 ≤ k + (i : ℤ) by omega)
      linarith only [hstep, ht, hw₁, hf₀]
    · intro ht
      have ht' : (k : ℚ) + i ≤ (j : ℚ) := by exact_mod_cast ht
      linarith only [ht', h]
  · simp only [if_neg h, add_zero]
    have hn : w ≤ f := le_of_not_gt h
    have hz : (i < ((j : ℤ) - k).toNat) ↔ k + (i : ℤ) < (j : ℤ) := by omega
    rw [hz]
    constructor
    · intro ht
      by_contra! hge
      have hge' : (j : ℚ) ≤ (k : ℚ) + i := by exact_mod_cast hge
      linarith only [hge', ht, hn]
    · intro ht
      have hstep : (k : ℚ) + i + 1 ≤ (j : ℚ) := by
        exact_mod_cast (show k + (i : ℤ) + 1 ≤ (j : ℤ) by omega)
      linarith only [hstep, hw₀, hf₁]

/-- A residue away from both period endpoints and the folded cut stays
away from all integer translates of that cut. -/
theorem armFolded_period_margin (q σ p B : ℚ) (j : ℕ) (i : ℤ)
    (hp : 0 < p) (h₀ : B < σ) (h₁ : B < p - σ)
    (hcut : B < |σ - p * (q - (⌊q⌋ : ℤ))|) :
    B < |(σ + p * j) - p * (q + (i : ℚ))| := by
  let k := ⌊q⌋
  let f : ℚ := q - (k : ℤ)
  have hf₀ : 0 ≤ f := sub_nonneg.mpr (Int.floor_le q)
  have hf₁ : f < 1 := sub_lt_iff_lt_add.mpr (by
    simpa only [add_comm] using Int.lt_floor_add_one q)
  have he : (σ + p * j) - p * (q + (i : ℚ)) =
      σ - p * f + p * (((j : ℤ) - k - i : ℤ) : ℚ) := by
    push_cast
    dsimp [f]
    ring
  rw [he]
  rcases lt_trichotomy ((j : ℤ) - k - i) 0 with h | h | h
  · have hstep : ((((j : ℤ) - k - i : ℤ) : ℚ)) ≤ -1 := by
      exact_mod_cast (show (j : ℤ) - k - i ≤ -1 by omega)
    have hfp := mul_nonneg hp.le hf₀
    have hdp := mul_le_mul_of_nonneg_left hstep hp.le
    exact lt_of_lt_of_le (by linarith only [h₁, hfp, hdp]) (neg_le_abs _)
  · simpa only [h, Int.cast_zero, mul_zero, add_zero] using hcut
  · have hstep : (1 : ℚ) ≤ ((((j : ℤ) - k - i : ℤ) : ℚ)) := by
      exact_mod_cast (show (1 : ℤ) ≤ (j : ℤ) - k - i by omega)
    have hfp := mul_lt_mul_of_pos_left hf₁ hp
    have hdp := mul_le_mul_of_nonneg_left hstep hp.le
    exact lt_of_lt_of_le (by linarith only [h₀, hfp, hdp]) (le_abs_self _)

/-- If the two actual side endpoints match the counted label bounds, the
native alternating row and column labels are the stored lists, with a
transpose determined by the parity of the residue. -/
theorem armFolded_native_labels (r m p σ b : ℕ) (deleted : List ℕ)
    (B : LownerLabelBounds) (hp : p % 2 = 1) (hb : b < 2)
    (hL : ∀ j : ℕ, σ + p * j < r ↔ j < B.lower)
    (hU : ∀ j : ℕ, σ + p * j < r + 2 * m ↔ j < B.upper)
    (hDel : ∀ j : ℕ, σ + p * j ∉ deleted) (j : ℕ) :
    ((σ + p * j : ℕ) : ℤ) ∈ (if b = 0 then rowSet r m deleted else colSet r m deleted) ↔
      j ∈ B.labels ((σ + r + b) % 2) := by
  have hBounds : B.lower ≤ B.upper := by
    by_contra! h
    have hh := (hL B.upper).mpr h
    exact (lt_irrefl B.upper) ((hU B.upper).mp (hh.trans_le (by omega)))
  rw [lownerLambda_compiled_node_mem _ _ _ _ _ hb, B.mem_labels _ _ hBounds, ← hL, ← hU]
  by_cases h : σ + p * j < r
  · have hu : σ + p * j < r + 2 * m := h.trans_le (by omega)
    simp [h, hu, hDel j]
  · have hge := le_of_not_gt h
    rw [lownerLambda_compiled_extra_parity hp hb hge]
    simp only [h, false_and, false_or, hge, true_and, Nat.mod_mod]
    omega

#print axioms armFolded_label_lt
#print axioms armFolded_period_lt
#print axioms armFolded_period_margin
#print axioms armFolded_native_labels

end CatalanCore.Uniform.Content.Generic.UR
