module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalFixed

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

theorem ClosedInterval.width_nonneg {I : ClosedInterval} {x : ℝ} (h : I.Has x) :
    0 ≤ I.width := sub_nonneg.mpr (h.1.trans h.2)

theorem ClosedInterval.width_point (q : ℚ) : (ClosedInterval.point q).width = 0 := sub_self _

theorem ClosedInterval.width_add (I J : ClosedInterval) :
    (I.add J).width = I.width + J.width := by
  unfold ClosedInterval.width ClosedInterval.add
  push_cast
  ring

theorem ClosedInterval.width_scale (I : ClosedInterval) (c : ℚ) :
    (I.scale c).width = |(c : ℝ)| * I.width := by
  unfold ClosedInterval.width ClosedInterval.scale
  split
  · rename_i hc
    rw [abs_of_nonneg (by exact_mod_cast hc)]
    push_cast
    ring
  · rename_i hc
    rw [abs_of_nonpos (by exact_mod_cast le_of_not_ge hc)]
    push_cast
    ring

theorem ClosedInterval.width_sub (I J : ClosedInterval) :
    (I.sub J).width = I.width + J.width := by
  rw [ClosedInterval.sub, ClosedInterval.width_add, ClosedInterval.width_scale]
  norm_num

theorem ClosedInterval.width_symmetric (q r : ℚ) :
    (ClosedInterval.symmetric q r).width = 2 * (r : ℝ) := by
  unfold ClosedInterval.width ClosedInterval.symmetric
  push_cast
  ring

def closedToFixed (T : ℕ) (I : ClosedInterval) : Iv :=
  ⟨(closedFixedPoint T I.1).lo, (closedFixedPoint T I.2).hi⟩

theorem closedToFixed_sound {T : ℕ} {I : ClosedInterval} {x : ℝ}
    (h : I.Has x) : EncT T (closedToFixed T I) x := by
  exact ⟨(closedFixedPoint_sound T I.1).1.trans
    (mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg T)),
    (mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg T)).trans
      (closedFixedPoint_sound T I.2).2⟩

theorem closedToFixed_width_lt (T : ℕ) (I : ClosedInterval) :
    (closedToFixed T I).tickWidth < (T : ℝ) * I.width + 2 := by
  let a := I.1.num * (T : ℤ)
  let b := I.2.num * (T : ℤ)
  have hl := (ediv_floor a (I.1.den : ℤ) (by exact_mod_cast I.1.den_pos)).2
  have hh := (ediv_floor (-b) (I.2.den : ℤ) (by exact_mod_cast I.2.den_pos)).2
  have ha : (a : ℝ) / (I.1.den : ℝ) = (T : ℝ) * (I.1 : ℝ) := by
    dsimp [a]
    push_cast
    rw [Rat.cast_def]
    ring
  have hb : (b : ℝ) / (I.2.den : ℝ) = (T : ℝ) * (I.2 : ℝ) := by
    dsimp [b]
    push_cast
    rw [Rat.cast_def]
    ring
  change (cdiv b I.2.den : ℝ) - (fdiv a I.1.den : ℝ) < _
  unfold cdiv fdiv ClosedInterval.width
  push_cast at hl hh ⊢
  rw [ha] at hl
  rw [neg_div, hb] at hh
  rw [mul_sub]
  linarith only [hl, hh]

theorem closedToFixed_width_two {T : ℕ} {I : ClosedInterval}
    (h : (T : ℝ) * I.width < 1) : (closedToFixed T I).tickWidth ≤ 2 := by
  have h' : (T : ℝ) * I.width + 2 < 3 := by linarith only [h]
  have hh := (closedToFixed_width_lt T I).trans h'
  unfold Iv.tickWidth at hh ⊢
  have hh' : (closedToFixed T I).hi - (closedToFixed T I).lo < (3 : ℤ) := by
    exact_mod_cast hh
  exact_mod_cast (show (closedToFixed T I).hi - (closedToFixed T I).lo ≤ (2 : ℤ) by omega)

theorem closedFromToFixed_width {T : ℕ} (hT : 0 < T) (I : ClosedInterval) :
    (closedFromFixed T (closedToFixed T I)).width ≤ I.width + 2 / (T : ℝ) := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [closedFromFixed_width, div_le_iff₀ ht]
  have h := (closedToFixed_width_lt T I).le
  calc
    _ ≤ (T : ℝ) * I.width + 2 := h
    _ = _ := by field_simp <;> ring

theorem closed_pow_log2_succ (n : ℕ) : (n : ℝ) < 2 ^ (n.log2 + 1) := by
  have h : n < 2 ^ (n.log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n
  exact_mod_cast h

theorem closedOddScale_ge_real (r : ℕ) : (2 : ℝ) ^ r ≤ (closedOddScale r : ℝ) := by
  exact_mod_cast closedOddScale_ge r

end CatalanCore.Uniform.Content.Generic.Eval
