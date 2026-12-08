module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Separation
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class

theorem helper_index_error (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) :
    |(helperCoordinate D x q : ℝ) + (q.2.1 : ℝ)| ≤ 4 := by
  have ho := keptOffset_range D (groupedResidueHelper D q)
  have ha : (0 : ℝ) ≤ (keptOffset D (groupedResidueHelper D q) : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ keptOffset D (groupedResidueHelper D q) by linarith [ho.1])
  have hb : (keptOffset D (groupedResidueHelper D q) : ℝ) < 1 := by exact_mod_cast ho.2
  unfold helperCoordinate helperInteger
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem crossingCut_error (D : ClassDRationalDesign) {x : ℝ} (hx : x < 0) (j : Fin D.poleCount) :
    |(D.crossingCut x j : ℝ) + x| ≤ 1 := by
  have ha : (0 : ℝ) < ((D.pole j).offset : ℝ) := by exact_mod_cast (D.pole j).offset_pos
  have hb : ((D.pole j).offset : ℝ) ≤ 1 := by exact_mod_cast (D.pole j).offset_le
  unfold ClassDRationalDesign.crossingCut
  by_cases ht : 0 ≤ -x - ((D.pole j).offset : ℝ)
  · have hl := Nat.le_ceil (-x - ((D.pole j).offset : ℝ))
    have hu := Nat.ceil_lt_add_one ht
    rw [abs_le]
    constructor <;> linarith
  · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge ht), Nat.cast_zero, zero_add, abs_of_neg hx]
    linarith

noncomputable def roundingBuffer (D : ClassDRationalDesign) (j : Fin D.poleCount) : ℕ :=
  ⌈|(D.pole j).headError| + 5⌉₊

/-- An interior lattice point survives bounded errors at both endpoints. -/
theorem buffered_interval_transport {h c k A X y E F L : ℝ}
    (hh : |h + A| ≤ E) (hc : |c + X| ≤ E) (hy : |y + k| ≤ F)
    (hL : E + F ≤ L) (hk₁ : min h c + L ≤ k) (hk₂ : k + L ≤ max h c) :
    min A X ≤ y ∧ y ≤ max A X := by
  rw [abs_le] at hh hc hy
  rcases le_total h c with hle | hle
  · rw [min_eq_left hle] at hk₁
    rw [max_eq_right hle] at hk₂
    have hAy : y ≤ A := by linarith [hh.1, hy.2]
    have hXy : X ≤ y := by linarith [hc.2, hy.1]
    exact ⟨(min_le_right A X).trans hXy, hAy.trans (le_max_left A X)⟩
  · rw [min_eq_right hle] at hk₁
    rw [max_eq_left hle] at hk₂
    have hAy : A ≤ y := by linarith [hh.2, hy.1]
    have hXy : y ≤ X := by linarith [hc.1, hy.2]
    exact ⟨(min_le_left A X).trans hAy, hXy.trans (le_max_right A X)⟩

theorem helper_interior_support (D : ClassDRationalDesign) (r : ℕ) {x : ℝ} (hx : x < 0)
    (q : GroupedResidueLabel D)
    (hk₁ : min ((D.pole q.1.val).head r) (D.crossingCut x q.1.val) + roundingBuffer D q.1.val ≤ q.2.1)
    (hk₂ : q.2.1 + roundingBuffer D q.1.val ≤ max ((D.pole q.1.val).head r) (D.crossingCut x q.1.val)) :
    min (-((D.pole q.1.val).headRate : ℝ) * (D.stride * r : ℕ)) x ≤ (helperCoordinate D x q : ℝ) ∧
    (helperCoordinate D x q : ℝ) ≤ max (-((D.pole q.1.val).headRate : ℝ) * (D.stride * r : ℕ)) x := by
  apply buffered_interval_transport (E := |(D.pole q.1.val).headError| + 1) (F := 4)
    (L := roundingBuffer D q.1.val)
  · have hh := D.head_close r q.1.val
    have hh' : |((D.pole q.1.val).head r : ℝ) +
        -((D.pole q.1.val).headRate : ℝ) * (D.stride * r : ℕ)| ≤ (D.pole q.1.val).headError := by
      simpa [sub_eq_add_neg, neg_mul] using hh
    exact hh'.trans (by linarith [le_abs_self (D.pole q.1.val).headError])
  · exact (crossingCut_error D hx q.1.val).trans (by linarith [abs_nonneg (D.pole q.1.val).headError])
  · exact helper_index_error D x q
  · have hh := Nat.le_ceil (|(D.pole q.1.val).headError| + 5)
    dsimp [roundingBuffer]
    linarith
  · exact_mod_cast hk₁
  · exact_mod_cast hk₂

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped

