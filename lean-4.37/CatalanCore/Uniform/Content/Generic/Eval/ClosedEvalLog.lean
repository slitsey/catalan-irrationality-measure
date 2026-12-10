module

public import CatalanCore.Uniform.Content.Generic.Eval.Log
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

abbrev ClosedInterval := ℚ × ℚ

def ClosedInterval.Has (I : ClosedInterval) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

def ClosedInterval.point (q : ℚ) : ClosedInterval := (q, q)

def ClosedInterval.add (I J : ClosedInterval) : ClosedInterval :=
  (I.1 + J.1, I.2 + J.2)

def ClosedInterval.scale (c : ℚ) (I : ClosedInterval) : ClosedInterval :=
  if 0 ≤ c then (c * I.1, c * I.2) else (c * I.2, c * I.1)

def ClosedInterval.sub (I J : ClosedInterval) : ClosedInterval :=
  I.add (J.scale (-1))

def ClosedInterval.symmetric (c r : ℚ) : ClosedInterval := (c - r, c + r)

/-- Round a rational interval outwards to the common fixed-point scale. -/
def ClosedInterval.round (T : ℕ) (I : ClosedInterval) : ClosedInterval :=
  ((⌊I.1 * T⌋ : ℚ) / T, (⌈I.2 * T⌉ : ℚ) / T)

theorem ClosedInterval.has_point (q : ℚ) : (ClosedInterval.point q).Has (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem ClosedInterval.has_add {I J : ClosedInterval} {x y : ℝ}
    (hI : I.Has x) (hJ : J.Has y) : (I.add J).Has (x + y) := by
  obtain ⟨hIl, hIh⟩ := hI
  obtain ⟨hJl, hJh⟩ := hJ
  unfold Has add
  push_cast
  exact ⟨add_le_add hIl hJl, add_le_add hIh hJh⟩

theorem ClosedInterval.has_scale {I : ClosedInterval} {x : ℝ}
    (hI : I.Has x) (c : ℚ) : (I.scale c).Has ((c : ℝ) * x) := by
  obtain ⟨hIl, hIh⟩ := hI
  unfold scale
  split
  · rename_i hc
    have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    unfold Has
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hIl hc', mul_le_mul_of_nonneg_left hIh hc'⟩
  · rename_i hc
    have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    unfold Has
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hIh hc', mul_le_mul_of_nonpos_left hIl hc'⟩

theorem ClosedInterval.has_sub {I J : ClosedInterval} {x y : ℝ}
    (hI : I.Has x) (hJ : J.Has y) : (I.sub J).Has (x - y) := by
  have h := ClosedInterval.has_add hI (ClosedInterval.has_scale hJ (-1))
  simpa only [ClosedInterval.sub, Rat.cast_neg, Rat.cast_one, neg_one_mul, sub_eq_add_neg] using h

theorem ClosedInterval.has_symmetric {c r : ℚ} {x : ℝ}
    (h : |x - (c : ℝ)| ≤ (r : ℝ)) : (ClosedInterval.symmetric c r).Has x := by
  unfold Has symmetric
  push_cast
  obtain ⟨hl, hh⟩ := abs_le.mp h
  constructor <;> linarith

theorem ClosedInterval.has_round {T : ℕ} (hT : 0 < T)
    {I : ClosedInterval} {x : ℝ} (hI : I.Has x) : (I.round T).Has x := by
  obtain ⟨hIl, hIh⟩ := hI
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  unfold Has round
  push_cast
  constructor
  · apply (div_le_iff₀ hT').mpr
    have h := Int.floor_le (I.1 * (T : ℚ))
    exact (show (⌊I.1 * (T : ℚ)⌋ : ℝ) ≤ (I.1 : ℝ) * T by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_right hIl hT'.le)
  · apply (le_div_iff₀ hT').mpr
    have h := Int.le_ceil (I.2 * (T : ℚ))
    exact (mul_le_mul_of_nonneg_right hIh hT'.le).trans
      (show (I.2 : ℝ) * T ≤ (⌈I.2 * (T : ℚ)⌉ : ℝ) by exact_mod_cast h)

/-- Finite atanh series, evaluated in Horner order. -/
private def atanhPoly (t : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, i => 2 / (2 * (i : ℚ) + 1) + t ^ 2 * atanhPoly t n (i + 1)

private theorem atanhPoly_cast (t : ℚ) (n i : ℕ) :
    (atanhPoly t n i : ℝ) =
      ∑ j ∈ Finset.range n, 2 * (t : ℝ) ^ (2 * j) / (2 * ((i : ℝ) + j) + 1) := by
  induction n generalizing i with
  | zero => simp [atanhPoly]
  | succ n ih =>
    rw [Finset.sum_range_succ', atanhPoly]
    push_cast
    rw [ih, Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      push_cast
      ring

private def logMantissa (m : ℚ) (n : ℕ) : ClosedInterval :=
  let t := (m - 1) / (m + 1)
  ClosedInterval.symmetric (t * atanhPoly t n 0) (2 * (t ^ (2 * n + 1) / (1 - t)))

private theorem logMantissa_sound {m : ℚ} (hm : 1 ≤ m) (n : ℕ) :
    (logMantissa m n).Has (Real.log (m : ℝ)) := by
  let t : ℚ := (m - 1) / (m + 1)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : (t : ℝ) = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
    simp only [t, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  have h0 : (0 : ℝ) ≤ t := by rw [ht]; positivity
  have h1 : (t : ℝ) < 1 := by
    rw [ht, div_lt_one (by linarith)]; linarith
  have hr : (1 + (t : ℝ)) / (1 - t) = (m : ℝ) := by rw [ht]; field_simp; ring
  have hpoly : ((t * atanhPoly t n 0 : ℚ) : ℝ) =
      ∑ j ∈ Finset.range n, 2 * (t : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    rw [Rat.cast_mul, atanhPoly_cast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    push_cast
    ring
  apply ClosedInterval.has_symmetric
  change |Real.log (m : ℝ) - ((t * atanhPoly t n 0 : ℚ) : ℝ)| ≤
    ((2 * (t ^ (2 * n + 1) / (1 - t)) : ℚ) : ℝ)
  rw [hpoly]
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
  simpa only [hr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    atanh_series (t : ℝ) h0 h1 n

/-- Binary range reduction followed by the atanh series. -/
def closedLogNat (k n : ℕ) : ClosedInterval :=
  let e := n.log2
  let m : ℚ := (n : ℚ) / (2 ^ e : ℕ)
  let depth := k / 3 + (e + 1).log2 + 4
  (logMantissa m depth).add ((logMantissa 2 depth).scale e)

theorem closedLogNat_sound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (closedLogNat k n).Has (Real.log (n : ℝ)) := by
  let e := n.log2
  let m : ℚ := (n : ℚ) / (2 ^ e : ℕ)
  have hp : (0 : ℚ) < (2 ^ e : ℕ) := by positivity
  have hm : 1 ≤ m := by
    dsimp [m]
    rw [le_div_iff₀ hp, one_mul]
    exact_mod_cast Nat.log2_self_le hn.ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm)
  have hs : Real.log (n : ℝ) = Real.log (m : ℝ) + (e : ℝ) * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul hm'.ne' (by positivity)]
    congr 1
    dsimp [m]
    push_cast
    field_simp
  dsimp only [closedLogNat]
  rw [hs]
  simpa only [Rat.cast_natCast, Rat.cast_ofNat] using
    ClosedInterval.has_add (logMantissa_sound hm _)
      (ClosedInterval.has_scale (logMantissa_sound (by norm_num : (1 : ℚ) ≤ 2) _) (e : ℚ))

def closedLogRat (k : ℕ) (q : ℚ) : ClosedInterval :=
  (closedLogNat k q.num.natAbs).sub (closedLogNat k q.den)

theorem closedLogRat_sound {q : ℚ} (hq : 0 < q) (k : ℕ) :
    (closedLogRat k q).Has (Real.log (q : ℝ)) := by
  have hnum : 0 < q.num := by exact Rat.num_pos.mpr hq
  have hn : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hcast : (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  rw [hcast, Real.log_div (by positivity) (by positivity)]
  exact ClosedInterval.has_sub (closedLogNat_sound hn k) (closedLogNat_sound q.den_pos k)

end CatalanCore.Uniform.Content.Generic.Eval

