module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import CatalanCore.Carried.TauCetiGaussSeries

@[expose] public section

/-!
# Taylor expansion of digamma about `7/2` (ledger row C09, theorem T1) and the recurrence (T3)

The digamma function is Mathlib's `Complex.digamma`; `psiR x = (Complex.digamma (x : ℂ)).re`.

* `psiR_gauss`: Gauss' series on the positive real axis (Tau Ceti `Complex.digamma_eq_gaussSeries`).
* `psi_taylor` (T1): for `|t| ≤ 1/2`,
  `|ψ(7/2 + t) - ψ(7/2) - Σ_{k<10} (-1)^k Z_{k+2} t^(k+1)| ≤ (7/10^7) |t|^11`,
  where `Z_s = zT s = Σ_n (n + 7/2)^(-s)` (the Hurwitz value `ζ(s, 7/2)`).
* `psiR_add_three` (T3): `ψ(x + 3) = ψ(x) + Σ_{k<3} 1/(x + k)` and `ψ(7/2) + γ = 46/15 - 2 log 2`.
-/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

open Complex

/-- Real digamma on the positive axis, through Mathlib's `Complex.digamma`. -/
noncomputable def psiR (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re

/-- `ζ(s, 7/2) = Σ_{n ≥ 0} (n + 7/2)^(-s)`. -/
noncomputable def zT (s : ℕ) : ℝ := ∑' n : ℕ, (((n : ℝ) + 7 / 2)⁻¹) ^ s

theorem summable_zT {s : ℕ} (hs : 2 ≤ s) : Summable (fun n : ℕ => (((n : ℝ) + 7 / 2)⁻¹) ^ s) := by
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : ((n : ℝ) + 7 / 2)⁻¹ ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    push_cast
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have h0 : (0 : ℝ) ≤ ((n : ℝ) + 7 / 2)⁻¹ := by positivity
  have h1' : ((n : ℝ) + 7 / 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith
  calc (((n : ℝ) + 7 / 2)⁻¹) ^ s ≤ (((n : ℝ) + 7 / 2)⁻¹) ^ 2 := pow_le_pow_of_le_one h0 h1' hs
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by rw [div_pow, one_pow]

/-! ### Gauss' series on the positive axis -/

theorem psiR_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + n)) (psiR x + Real.eulerMascheroniConstant) := by
  have hreg : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd := Complex.digamma_eq_gaussSeries hreg
  have hs := (Complex.summable_gaussSeries (x : ℂ)).hasSum
  have hre := Complex.hasSum_re hs
  have e : ∀ n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)).re = 1 / ((n : ℝ) + 1) - 1 / (x + n) := by
    intro n
    have : (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)) = ((1 / ((n : ℝ) + 1) - 1 / (x + n) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  simp only [e] at hre
  have hval : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))).re =
      psiR x + Real.eulerMascheroniConstant := by
    have := congrArg Complex.re hd
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at this
    unfold psiR
    linarith
  rw [hval] at hre
  exact hre

/-! ### Expansion of one term -/

theorem term_expand (u t : ℝ) (hu : 0 < u) (hut : 0 < u + t) (D : ℕ) :
    1 / u - 1 / (u + t) = (∑ k ∈ Finset.range D, (-1) ^ k * t ^ (k + 1) / u ^ (k + 2)) +
      (-1) ^ D * t ^ (D + 1) / (u ^ (D + 1) * (u + t)) := by
  induction D with
  | zero =>
    have h1 : u ≠ 0 := hu.ne'
    have h2 : u + t ≠ 0 := hut.ne'
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_add, pow_one, one_mul]
    field_simp
    try ring
  | succ D ih =>
    rw [ih, Finset.sum_range_succ]
    have h1 : u ≠ 0 := hu.ne'
    have h2 : u + t ≠ 0 := hut.ne'
    field_simp
    try ring

/-! ### The tail constant -/

theorem tail_step (N : ℕ) :
    (1 : ℝ) / ((((N + 1 : ℕ) : ℝ) + 7 / 2) ^ 11 * (((N + 1 : ℕ) : ℝ) + 3)) ≤
      (1 / 4 : ℝ) ^ 10 * (1 / ((N : ℝ) + 3) - 1 / (((N + 1 : ℕ) : ℝ) + 3)) := by
  push_cast
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (N : ℝ) + 1 + 3 := ⟨_, rfl⟩
  have ha4 : (4 : ℝ) ≤ a := by rw [ha]; linarith
  have e1 : (N : ℝ) + 3 = a - 1 := by rw [ha]; ring
  have e2 : (N : ℝ) + 1 + 7 / 2 = a + 1 / 2 := by rw [ha]; ring
  rw [← ha, e1, e2]
  have hpos : 0 < a - 1 := by linarith
  have h1 : (4 : ℝ) ^ 10 ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) ha4 10
  have h2 : a ^ 11 ≤ (a + 1 / 2) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
  have h3 : (4 : ℝ) ^ 10 * (a - 1) ≤ (a + 1 / 2) ^ 11 := by
    have i1 : (4 : ℝ) ^ 10 * (a - 1) ≤ a ^ 10 * (a - 1) := mul_le_mul_of_nonneg_right h1 hpos.le
    have i2 : a ^ 10 * (a - 1) ≤ a ^ 10 * a := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have i3 : a ^ 10 * a = a ^ 11 := by ring
    linarith
  have h4 : (1 : ℝ) / ((a + 1 / 2) ^ 11 * a) ≤ 1 / ((4 : ℝ) ^ 10 * (a - 1) * a) := by
    apply one_div_le_one_div_of_le (mul_pos (mul_pos (by positivity) hpos) (by linarith))
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : (1 / 4 : ℝ) ^ 10 * (1 / (a - 1) - 1 / a) = 1 / ((4 : ℝ) ^ 10 * (a - 1) * a) := by
    have h6 : a ≠ 0 := by linarith
    have h7 : a - 1 ≠ 0 := hpos.ne'
    field_simp
    try ring
  rw [h5]
  exact h4

theorem sum_tail_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3)) ≤ 7 / 10 ^ 7 := by
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3)) ≤
      1 / ((7 / 2 : ℝ) ^ 11 * 3) + (1 / 4 : ℝ) ^ 10 * (1 / 3 - 1 / ((N : ℝ) + 3)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := add_le_add ih (tail_step N)
      push_cast at this ⊢
      linarith
  rcases N with _ | N
  · norm_num
  · refine (key N).trans ?_
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : (1 / 4 : ℝ) ^ 10 * (1 / 3 - 1 / ((N : ℝ) + 3)) ≤ (1 / 4 : ℝ) ^ 10 * (1 / 3) := by
      have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 10 * (1 / ((N : ℝ) + 3)) := by positivity
      nlinarith
    have : 1 / ((7 / 2 : ℝ) ^ 11 * 3) + (1 / 4 : ℝ) ^ 10 * (1 / 3) ≤ 7 / 10 ^ 7 := by norm_num
    linarith

/-! ### T1 -/

/-- The Taylor polynomial of `ψ` about `7/2`, with the Hurwitz values `zT`. -/
noncomputable def taylorPoly (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 10, (-1) ^ k * zT (k + 2) * t ^ (k + 1)

/-- **T1.** Taylor expansion of Mathlib's digamma about `7/2` with remainder. -/
theorem psi_taylor (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |psiR (7 / 2 + t) - psiR (7 / 2) - taylorPoly t| ≤ 7 / 10 ^ 7 * |t| ^ 11 := by
  have ht1 := (abs_le.mp ht)
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 7 / 2 := fun n => by positivity
  have hpos2 : ∀ n : ℕ, 0 < (n : ℝ) + 7 / 2 + t := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  -- difference of the two Gauss series
  have hA : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 7 / 2) - 1 / ((n : ℝ) + 7 / 2 + t))
      (psiR (7 / 2 + t) - psiR (7 / 2)) := by
    have h1 := psiR_hasSum (x := 7 / 2 + t) (by linarith)
    have h2 := psiR_hasSum (x := 7 / 2) (by norm_num)
    have := h1.sub h2
    convert this using 1 <;> first | (funext n; ring) | ring
  -- the polynomial part
  have hP : HasSum (fun n : ℕ => ∑ k ∈ Finset.range 10,
      (-1) ^ k * t ^ (k + 1) / ((n : ℝ) + 7 / 2) ^ (k + 2)) (taylorPoly t) := by
    unfold taylorPoly
    apply hasSum_sum
    intro k _
    have hz : HasSum (fun n : ℕ => (((n : ℝ) + 7 / 2)⁻¹) ^ (k + 2)) (zT (k + 2)) :=
      (summable_zT (by omega)).hasSum
    have := hz.mul_left ((-1) ^ k * t ^ (k + 1))
    convert this using 1 <;> first | (funext n; rw [inv_pow]; ring) | (funext n; ring) | ring
  have hR := hA.sub hP
  have hRn : ∀ n : ℕ, (1 / ((n : ℝ) + 7 / 2) - 1 / ((n : ℝ) + 7 / 2 + t)) -
      ∑ k ∈ Finset.range 10, (-1) ^ k * t ^ (k + 1) / ((n : ℝ) + 7 / 2) ^ (k + 2) =
      t ^ 11 / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 7 / 2 + t)) := by
    intro n
    have h := term_expand ((n : ℝ) + 7 / 2) t (hpos n) (hpos2 n) 10
    rw [h]
    have h10 : ((-1 : ℝ) ^ 10) = 1 := by norm_num
    rw [h10]
    ring
  have hb : ∀ n : ℕ, ‖(1 / ((n : ℝ) + 7 / 2) - 1 / ((n : ℝ) + 7 / 2 + t)) -
      ∑ k ∈ Finset.range 10, (-1) ^ k * t ^ (k + 1) / ((n : ℝ) + 7 / 2) ^ (k + 2)‖ ≤
      |t| ^ 11 * (1 / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3))) := by
    intro n
    have hu : 0 < ((n : ℝ) + 7 / 2) ^ 11 := by have := hpos n; positivity
    rw [hRn n, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hu (hpos2 n))]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hle : (n : ℝ) + 3 ≤ (n : ℝ) + 7 / 2 + t := by linarith
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos hu (by positivity))
    exact mul_le_mul_of_nonneg_left hle hu.le
  have hnn : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3)) := fun n => by positivity
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3))) :=
    summable_of_sum_range_le hnn (fun N => sum_tail_le N)
  have hts : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3)) ≤ 7 / 10 ^ 7 :=
    Real.tsum_le_of_sum_range_le hnn (fun N => sum_tail_le N)
  have hg : HasSum (fun n : ℕ => |t| ^ 11 * (1 / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3))))
      (|t| ^ 11 * ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3))) :=
    hsum.hasSum.mul_left _
  have hnorm := tsum_of_norm_bounded hg hb
  have ht2 : ∑' n : ℕ, ((1 / ((n : ℝ) + 7 / 2) - 1 / ((n : ℝ) + 7 / 2 + t)) -
      ∑ k ∈ Finset.range 10, (-1) ^ k * t ^ (k + 1) / ((n : ℝ) + 7 / 2) ^ (k + 2)) =
      psiR (7 / 2 + t) - psiR (7 / 2) - taylorPoly t := hR.tsum_eq
  rw [ht2, Real.norm_eq_abs] at hnorm
  have h11 : 0 ≤ |t| ^ 11 := by positivity
  calc |psiR (7 / 2 + t) - psiR (7 / 2) - taylorPoly t|
      ≤ |t| ^ 11 * ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 7 / 2) ^ 11 * ((n : ℝ) + 3)) := hnorm
    _ ≤ |t| ^ 11 * (7 / 10 ^ 7) := mul_le_mul_of_nonneg_left hts h11
    _ = 7 / 10 ^ 7 * |t| ^ 11 := by ring

/-! ### T3: the recurrence and the centre value -/

theorem psiR_add_three {x : ℝ} (hx : 0 < x) :
    psiR (x + 3) = psiR x + (1 / x + 1 / (x + 1) + 1 / (x + 2)) := by
  have hreg : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h := Complex.digamma_apply_add_nat hreg 3
  have h2 := congrArg Complex.re h
  unfold psiR
  have e : ((x + 3 : ℝ) : ℂ) = (x : ℂ) + ((3 : ℕ) : ℂ) := by push_cast; ring
  rw [e, h2]
  have hs : ∀ k : ℕ, (((x : ℂ) + (k : ℂ))⁻¹).re = 1 / (x + k) := by
    intro k
    have : (((x : ℂ) + (k : ℂ))⁻¹) = ((1 / (x + k) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  simp only [Complex.add_re, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hs]
  push_cast
  ring

/-- `ψ(7/2) + γ = 46/15 - 2 log 2`. -/
theorem psiR_centre : psiR (7 / 2) + Real.eulerMascheroniConstant = 46 / 15 - 2 * Real.log 2 := by
  have h := psiR_add_three (x := 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) + 3 = 7 / 2 := by norm_num
  rw [e] at h
  have hc : Complex.digamma (((1 / 2 : ℝ)) : ℂ) =
      ((-2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    have e2 : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by norm_num
    rw [e2, Complex.digamma_one_half]
    push_cast
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    try ring
  have hh : psiR (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    unfold psiR
    rw [hc, Complex.ofReal_re]
  have hsum : (1 / (1 / 2 : ℝ) + 1 / (1 / 2 + 1) + 1 / (1 / 2 + 2)) = 46 / 15 := by norm_num
  rw [h, hh, hsum]
  ring

end CatalanCore.Uniform.Content.Generic.Eval
