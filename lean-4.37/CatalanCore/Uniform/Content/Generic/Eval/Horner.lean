module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Fixed-point Horner evaluation with floor division

`hornerL t cs` is the integer Horner scheme `c_0 + ⌊t (c_1 + ⌊t (c_2 + ...)/2^64⌋)/2^64⌋` at scale
`2^64` (Euclidean division by a positive number is the floor).  Its real counterpart is
`polyR x cs = Σ_k (c_k/2^64) x^k`.  For `|t| ≤ 2^63` (so `|x| = |t/2^64| ≤ 1/2`) every step
loses at most one unit and contracts by at most `1/2`, so the error is at most `2/2^64`, with no
interval arithmetic (`hornerL_err`).  `poly_perturb` bounds the further change from the real
coefficients `a_k` and the real argument `t`.
-/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

/-- The fixed-point scale `2^64`. -/
def fpS : ℤ := 2 ^ 64

theorem fpS_cast : ((fpS : ℤ) : ℝ) = 2 ^ 64 := by
  unfold fpS
  norm_num

theorem fpS_pos : 0 < fpS := by unfold fpS; norm_num

def hornerL (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + (t * hornerL t cs) / fpS

/-- `Σ_k (c_k / 2^64) x^k`. -/
noncomputable def polyR (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) / 2 ^ 64 + x * polyR x cs

theorem ediv_floor (a d : ℤ) (hd : 0 < d) :
    ((a / d : ℤ) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d < ((a / d : ℤ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((a / d : ℤ) : ℝ) * d ≤ a := by exact_mod_cast Int.ediv_mul_le a hd.ne'
  have h2 : (a : ℝ) < (((a / d : ℤ) : ℝ) + 1) * d := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  constructor
  · rw [le_div_iff₀ hdR]; exact h1
  · rw [div_lt_iff₀ hdR]; exact h2

theorem hornerL_err (t : ℤ) (ht : |(t : ℝ)| ≤ 2 ^ 63) : ∀ cs : List ℤ,
    |(hornerL t cs : ℝ) / 2 ^ 64 - polyR ((t : ℝ) / 2 ^ 64) cs| ≤ 2 / 2 ^ 64
  | [] => by norm_num [hornerL, polyR]
  | c :: cs => by
    have ih := hornerL_err t ht cs
    have hu : |(t : ℝ) / 2 ^ 64| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
      norm_num
      linarith
    obtain ⟨f1, f2⟩ := ediv_floor (t * hornerL t cs) fpS fpS_pos
    simp only [hornerL, polyR]
    generalize ((t * hornerL t cs) / fpS : ℤ) = qz at f1 f2 ⊢
    push_cast at f1 f2 ⊢
    rw [fpS_cast] at f1 f2
    generalize (hornerL t cs : ℝ) = Hc at f1 f2 ih
    generalize polyR ((t : ℝ) / 2 ^ 64) cs = P at ih ⊢
    have hp : (0 : ℝ) < 2 ^ 64 := by positivity
    have hA1 : ((qz : ℝ) - (t : ℝ) * Hc / 2 ^ 64) / 2 ^ 64 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    have hA2 : -(1 / 2 ^ 64 : ℝ) < ((qz : ℝ) - (t : ℝ) * Hc / 2 ^ 64) / 2 ^ 64 := by
      rw [lt_div_iff₀ hp]
      have : -(1 / 2 ^ 64 : ℝ) * 2 ^ 64 = -1 := by norm_num
      linarith
    have hB : |(t : ℝ) / 2 ^ 64 * (Hc / 2 ^ 64 - P)| ≤ 1 / 2 ^ 64 := by
      rw [abs_mul]
      calc |(t : ℝ) / 2 ^ 64| * |Hc / 2 ^ 64 - P| ≤ 1 / 2 * (2 / 2 ^ 64) :=
            mul_le_mul hu ih (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 64 := by ring
    obtain ⟨hB1, hB2⟩ := abs_le.mp hB
    rw [abs_le]
    constructor <;> linarith

theorem polyR_sum (x : ℝ) : ∀ cs : List ℤ,
    polyR x cs = ∑ k ∈ Finset.range cs.length, ((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64 * x ^ k
  | [] => by simp [polyR]
  | c :: cs => by
    rw [polyR, polyR_sum x cs, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    have h : ∀ k ∈ Finset.range cs.length, x * (((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64 * x ^ k) =
        (((c :: cs).getD (k + 1) 0 : ℤ) : ℝ) / 2 ^ 64 * x ^ (k + 1) := fun k _ => by
      rw [List.getD_cons_succ]; ring
    rw [Finset.sum_congr rfl h]
    simp only [List.getD_cons_zero, pow_zero, mul_one]
    ring

theorem pow_diff_le (u t δ : ℝ) (hu : |u| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) (h : |u - t| ≤ δ) :
    ∀ k : ℕ, |u ^ k - t ^ k| ≤ 2 * k * (1 / 2) ^ k * δ
  | 0 => by simp
  | k + 1 => by
    have ih := pow_diff_le u t δ hu ht h k
    have e : u ^ (k + 1) - t ^ (k + 1) = u * (u ^ k - t ^ k) + t ^ k * (u - t) := by ring
    rw [e]
    have h1 : |u * (u ^ k - t ^ k)| ≤ 1 / 2 * (2 * k * (1 / 2) ^ k * δ) := by
      rw [abs_mul]
      exact mul_le_mul hu ih (abs_nonneg _) (by norm_num)
    have h2 : |t ^ k * (u - t)| ≤ (1 / 2) ^ k * δ := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht k) h (abs_nonneg _) (by positivity)
    calc |u * (u ^ k - t ^ k) + t ^ k * (u - t)|
        ≤ |u * (u ^ k - t ^ k)| + |t ^ k * (u - t)| := abs_add_le _ _
      _ ≤ 1 / 2 * (2 * k * (1 / 2) ^ k * δ) + (1 / 2) ^ k * δ := add_le_add h1 h2
      _ = 2 * ((k + 1 : ℕ) : ℝ) * (1 / 2) ^ (k + 1) * δ := by push_cast; ring

theorem geom_half_le (n : ℕ) : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [this]
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

/-- Change of the polynomial when the coefficients move to `a_k` (within `ε` each) and the
argument moves from `u` to `t` (within `δ`). -/
theorem poly_perturb (cs : List ℤ) (a : ℕ → ℝ) (ε δ Amax u t : ℝ)
    (hu : |u| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) (hut : |u - t| ≤ δ) (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hε : ∀ k < cs.length, |((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64 - a k| ≤ ε)
    (hA : ∑ k ∈ Finset.range cs.length,
      (|((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64| + ε) * (2 * k * (1 / 2) ^ k) ≤ Amax) :
    |polyR u cs - ∑ k ∈ Finset.range cs.length, a k * t ^ k| ≤ 2 * ε + δ * Amax := by
  rw [polyR_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range cs.length,
      |((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64 * u ^ k - a k * t ^ k| ≤
        ε * (1 / 2) ^ k +
          δ * ((|((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64| + ε) * (2 * k * (1 / 2) ^ k)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hc := hε k hk'
    set cr : ℝ := ((cs.getD k 0 : ℤ) : ℝ) / 2 ^ 64 with hcr
    have e : cr * u ^ k - a k * t ^ k = (cr - a k) * u ^ k + a k * (u ^ k - t ^ k) := by ring
    rw [e]
    have h1 : |(cr - a k) * u ^ k| ≤ ε * (1 / 2) ^ k := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) hu k) (by positivity) hε0
    have ha : |a k| ≤ |cr| + ε := by
      have : |a k| ≤ |cr| + |cr - a k| := by
        have := abs_sub_le (a k) cr 0
        simp only [sub_zero] at this
        rw [abs_sub_comm (a k) cr] at this
        linarith
      linarith
    have hd := pow_diff_le u t δ hu ht hut k
    have h2 : |a k * (u ^ k - t ^ k)| ≤ δ * ((|cr| + ε) * (2 * k * (1 / 2) ^ k)) := by
      rw [abs_mul]
      have hk0 : (0 : ℝ) ≤ 2 * k * (1 / 2) ^ k := by positivity
      calc |a k| * |u ^ k - t ^ k| ≤ (|cr| + ε) * (2 * k * (1 / 2) ^ k * δ) :=
            mul_le_mul ha hd (abs_nonneg _) (add_nonneg (abs_nonneg _) hε0)
        _ = δ * ((|cr| + ε) * (2 * k * (1 / 2) ^ k)) := by ring
    calc _ ≤ |(cr - a k) * u ^ k| + |a k * (u ^ k - t ^ k)| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have g := geom_half_le cs.length
  have := mul_le_mul_of_nonneg_left g hε0
  have := mul_le_mul_of_nonneg_left hA hδ
  linarith

end CatalanCore.Uniform.Content.Generic.Eval
