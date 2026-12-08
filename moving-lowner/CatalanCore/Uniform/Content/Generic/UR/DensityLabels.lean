module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Density, the label-count lemma (per-prime error, C01 step 9)

The `p` discrete class labels `r/n`, `0 ≤ r < p` (`x = p/n`), against the continuum label measure: for
`0 ≤ a ≤ b ≤ p/n` the number of labels `r/n ∈ [a, b)` is `n (b - a)` up to `1`
(`label_count`).  Summing over the `O(1)` intervals of the type partition of a cell gives the count error
`ε = O(1)` of `ladder_close` (`UR/DensityError`).
-/

set_option autoImplicit false

open Finset

namespace CatalanCore.Uniform.Content.Generic.UR

/-- **The label count.**  `#{r < p : a ≤ r/n < b} = ⌈n b⌉ - ⌈n a⌉`, within `1` of `n (b - a)`. -/
theorem label_count {n p : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (p : ℝ) / n) :
    |(((Finset.range p).filter (fun r : ℕ => a ≤ (r : ℝ) / n ∧ (r : ℝ) / n < b)).card : ℝ) -
        n * (b - a)| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : (n : ℝ) * b ≤ p := by
    have := mul_le_mul_of_nonneg_left hb hn'.le
    rwa [mul_div_cancel₀ _ hn'.ne'] at this
  have hset : (Finset.range p).filter (fun r : ℕ => a ≤ (r : ℝ) / n ∧ (r : ℝ) / n < b) =
      Finset.Ico ⌈(n : ℝ) * a⌉₊ ⌈(n : ℝ) * b⌉₊ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    rw [le_div_iff₀ hn', div_lt_iff₀ hn']
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨Nat.ceil_le.mpr (by linarith [mul_comm (n : ℝ) a, mul_comm (n : ℝ) b]), (Nat.lt_ceil).mpr (by linarith [mul_comm (n : ℝ) a, mul_comm (n : ℝ) b])⟩
    · rintro ⟨h1, h2⟩
      have h2' : (r : ℝ) < n * b := Nat.lt_ceil.mp h2
      refine ⟨?_, by linarith [Nat.ceil_le.mp h1, mul_comm (n : ℝ) a], by linarith [mul_comm (n : ℝ) b]⟩
      have : (r : ℝ) < p := by linarith
      exact_mod_cast this
  rw [hset, Nat.card_Ico]
  have hna : 0 ≤ (n : ℝ) * a := by positivity
  have h1 := Nat.le_ceil ((n : ℝ) * a)
  have h2 := Nat.ceil_lt_add_one hna
  have hnb0 : 0 ≤ (n : ℝ) * b := by nlinarith
  have h3 := Nat.le_ceil ((n : ℝ) * b)
  have h4 := Nat.ceil_lt_add_one hnb0
  have hle : ⌈(n : ℝ) * a⌉₊ ≤ ⌈(n : ℝ) * b⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left hab hn'.le)
  rw [Nat.cast_sub hle, abs_le]
  constructor <;> nlinarith

lemma card_label_eq_le_one {n : ℕ} (hn : 0 < n) (p : ℕ) (c : ℝ) :
    ((Finset.range p).filter (fun r : ℕ => (r : ℝ) / n = c)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r hr s hs => ?_
  simp only [Finset.mem_filter] at hr hs
  have hn' : (0 : ℝ) ≠ n := by exact_mod_cast hn.ne
  have h1 : (r : ℝ) = s := by
    have := hr.2.trans hs.2.symm
    field_simp at this
    exact this
  exact_mod_cast h1

/-- **The label count of an interval of any inclusion pattern.**  A set `S` of labels squeezed between
`(a, b)` and `[a, b]` has `n (b - a)` elements up to `2`. -/
theorem label_count_between {n p : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (p : ℝ) / n) (S : Finset ℕ) (hS : S ⊆ Finset.range p)
    (hlo : ∀ r ∈ Finset.range p, a < (r : ℝ) / n → (r : ℝ) / n < b → r ∈ S)
    (hhi : ∀ r ∈ S, a ≤ (r : ℝ) / n ∧ (r : ℝ) / n ≤ b) :
    |(S.card : ℝ) - n * (b - a)| ≤ 2 := by
  set A := (Finset.range p).filter (fun r : ℕ => a ≤ (r : ℝ) / n ∧ (r : ℝ) / n < b) with hA
  have h1 := label_count hn ha hab hb
  rw [← hA] at h1
  have hca := card_label_eq_le_one hn p a
  have hcb := card_label_eq_le_one hn p b
  have hSA : S ⊆ A ∪ (Finset.range p).filter (fun r : ℕ => (r : ℝ) / n = b) := by
    intro r hr
    obtain ⟨h2, h3⟩ := hhi r hr
    rcases lt_or_eq_of_le h3 with h4 | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS hr, h2, h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS hr, h4⟩)
  have hAS : A ⊆ S ∪ (Finset.range p).filter (fun r : ℕ => (r : ℝ) / n = a) := by
    intro r hr
    rw [hA, Finset.mem_filter] at hr
    obtain ⟨hr1, h2, h3⟩ := hr
    rcases lt_or_eq_of_le h2 with h4 | h4
    · exact Finset.mem_union_left _ (hlo r hr1 h4 h3)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr1, h4.symm⟩)
  have c1 : S.card ≤ A.card + 1 :=
    (Finset.card_le_card hSA).trans ((Finset.card_union_le _ _).trans (by omega))
  have c2 : A.card ≤ S.card + 1 :=
    (Finset.card_le_card hAS).trans ((Finset.card_union_le _ _).trans (by omega))
  have c1' : (S.card : ℝ) ≤ A.card + 1 := by exact_mod_cast c1
  have c2' : (A.card : ℝ) ≤ S.card + 1 := by exact_mod_cast c2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end CatalanCore.Uniform.Content.Generic.UR
