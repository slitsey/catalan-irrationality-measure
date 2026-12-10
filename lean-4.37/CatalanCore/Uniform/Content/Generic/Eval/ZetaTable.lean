module

public import CatalanCore.Uniform.Content.Generic.Eval.PsiTaylor
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The checked table `ζ(s, 7/2)`, `s = 2..11`

`zT s = Σ_n (n + 7/2)^(-s)` (defined in `PsiTaylor`).  The table `zTabZ` holds integers `z_k` with
`z_k / 2^64 ≤ zT (k+2) ≤ (z_k + 2^26) / 2^64`, i.e. an enclosure of width `2^-38`.

* `s = 2`: `zT 2 = π²/2 - (4 + 4/9 + 4/25)` from Mathlib `hasSum_zeta_two` and `Real.pi_gt_d20`.
* `s = 3..11`: partial sum over `n < M` plus a two-sided telescoping tail.  With
  `G_p(v) = 1/(v (v+1) ... (v+p-1))` and `s = p + 1`:
  `G_{p+1}(x) ≤ x^(-s) ≤ G_{p+1}(x - p)` and `G_p(v) - G_p(v+1) = p G_{p+1}(v)`, so the tail
  `Σ_{n ≥ M} (n + 7/2)^(-s)` lies between `G_p(M + 7/2)/p` and `G_p(M + 7/2 - p)/p`.
  The integer evaluation (`zLo`, `zHi` at scale `2^72`) is checked by `decide +kernel`.
-/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

/-! ### Rising products and the telescoping identity -/

/-- `G_p(v) = 1 / (v (v+1) ... (v+p-1))`. -/
noncomputable def Gp (p : ℕ) (v : ℝ) : ℝ := (∏ i ∈ Finset.range p, (v + i))⁻¹

theorem Gp_nonneg {p : ℕ} {v : ℝ} (hv : 0 < v) : 0 ≤ Gp p v := by
  unfold Gp
  apply inv_nonneg.mpr
  apply Finset.prod_nonneg
  intro i _
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem inv_tel (A B v p : ℝ) (hA : 0 < A) (hv : 0 < v) (hp : 0 ≤ p) (h : v * A = B * (v + p)) :
    B⁻¹ - A⁻¹ = p * (B * (v + p))⁻¹ := by
  have hvp : 0 < v + p := by linarith
  have hvp' : v + p ≠ 0 := hvp.ne'
  have hB : B = v * A / (v + p) := by
    field_simp
    linarith
  rw [hB]
  have h1 : v ≠ 0 := hv.ne'
  have h2 : A ≠ 0 := hA.ne'
  have h3 : v + p ≠ 0 := hvp.ne'
  field_simp
  try ring

theorem Gp_telescope {p : ℕ} {v : ℝ} (hv : 0 < v) :
    Gp p v - Gp p (v + 1) = p * Gp (p + 1) v := by
  unfold Gp
  have hA : 0 < ∏ i ∈ Finset.range p, (v + 1 + i) :=
    Finset.prod_pos (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have h1 : ∏ i ∈ Finset.range (p + 1), (v + i) = (∏ i ∈ Finset.range p, (v + i)) * (v + p) := by
    rw [Finset.prod_range_succ]
  have h2 : ∏ i ∈ Finset.range (p + 1), (v + i) = v * ∏ i ∈ Finset.range p, (v + 1 + i) := by
    rw [Finset.prod_range_succ']
    have : ∏ i ∈ Finset.range p, (v + ((i + 1 : ℕ) : ℝ)) = ∏ i ∈ Finset.range p, (v + 1 + i) :=
      Finset.prod_congr rfl (fun i _ => by push_cast; ring)
    rw [this]
    push_cast
    ring
  rw [h1]
  exact inv_tel _ _ v p hA hv (Nat.cast_nonneg p) (by rw [← h1, h2])

theorem Gp_le_inv_pow (p : ℕ) {x : ℝ} (hx : 0 < x) : Gp p x ≤ (x⁻¹) ^ p := by
  unfold Gp
  rw [inv_pow]
  apply inv_anti₀ (pow_pos hx p)
  calc x ^ p = ∏ _i ∈ Finset.range p, x := by simp
    _ ≤ ∏ i ∈ Finset.range p, (x + i) :=
      Finset.prod_le_prod₀ (fun _ _ => hx.le)
        (fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)

theorem inv_pow_le_Gp (p : ℕ) {x : ℝ} (hx : (p : ℝ) < x) :
    (x⁻¹) ^ (p + 1) ≤ Gp (p + 1) (x - p) := by
  unfold Gp
  rw [inv_pow]
  have hpos : ∀ i ∈ Finset.range (p + 1), 0 < x - p + (i : ℝ) := fun i _ => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  apply inv_anti₀ (Finset.prod_pos hpos)
  calc ∏ i ∈ Finset.range (p + 1), (x - p + (i : ℝ)) ≤ ∏ _i ∈ Finset.range (p + 1), x :=
        Finset.prod_le_prod₀ (fun i hi => (hpos i hi).le) (fun i hi => by
          have : (i : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          linarith)
    _ = x ^ (p + 1) := by simp

/-! ### Partial sums of the telescoping bounds -/

theorem tail_lower (p : ℕ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    Gp p c - Gp p (c + N) ≤ p * ∑ n ∈ Finset.range N, ((c + n)⁻¹) ^ (p + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hv : 0 < c + (N : ℝ) := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
    have ht := Gp_telescope (p := p) hv
    have hle := Gp_le_inv_pow (p + 1) hv
    have e : c + ((N + 1 : ℕ) : ℝ) = c + N + 1 := by push_cast; ring
    rw [e]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := mul_le_mul_of_nonneg_left hle hp
    nlinarith

theorem tail_upper (p : ℕ) {c : ℝ} (hc : (p : ℝ) < c) (N : ℕ) :
    p * ∑ n ∈ Finset.range N, ((c + n)⁻¹) ^ (p + 1) ≤ Gp p (c - p) - Gp p (c - p + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hv : 0 < c - p + (N : ℝ) := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
    have ht := Gp_telescope (p := p) hv
    have hx : (p : ℝ) < c + N := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
    have hle := inv_pow_le_Gp p hx
    have e1 : c + (N : ℝ) - p = c - p + N := by ring
    rw [e1] at hle
    have e : c - p + ((N + 1 : ℕ) : ℝ) = c - p + N + 1 := by push_cast; ring
    rw [e]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := mul_le_mul_of_nonneg_left hle hp
    nlinarith

theorem tail_bounds (p : ℕ) (hp : 1 ≤ p) {c : ℝ} (hc : (p : ℝ) < c)
    (hs : Summable (fun n : ℕ => ((c + n)⁻¹) ^ (p + 1))) :
    Gp p c ≤ p * ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) ∧
      p * ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) ≤ Gp p (c - p) := by
  have hc0 : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg p) hc
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnn : ∀ n : ℕ, 0 ≤ ((c + n)⁻¹) ^ (p + 1) := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 0 < c + (n : ℝ) := by linarith
    positivity
  constructor
  · -- lower: Gp p c ≤ p * S + Gp p (c + N) for all N, and Gp p (c + N) → 0
    have hN : ∀ N : ℕ, Gp p c ≤ p * ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) + Gp p (c + N) := by
      intro N
      have h1 := tail_lower p hc0 N
      have h2 : ∑ n ∈ Finset.range N, ((c + n)⁻¹) ^ (p + 1) ≤ ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) :=
        hs.sum_le_tsum _ (fun n _ => hnn n)
      have := mul_le_mul_of_nonneg_left h2 hpR.le
      linarith
    have hlim : Filter.Tendsto (fun N : ℕ => Gp p (c + N)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N : ℕ => c + (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have h1 : Filter.Tendsto (fun N : ℕ => (c + (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp h0
      have h2 : Filter.Tendsto (fun N : ℕ => ((c + (N : ℝ))⁻¹) ^ p) Filter.atTop (nhds 0) := by
        have := h1.pow p
        rwa [zero_pow (by omega)] at this
      refine squeeze_zero (fun N => Gp_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith))
        (fun N => Gp_le_inv_pow p (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)) h2
    have hT : Filter.Tendsto (fun N : ℕ => p * ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) + Gp p (c + N))
        Filter.atTop (nhds (p * ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) + 0)) :=
      tendsto_const_nhds.add hlim
    have := ge_of_tendsto' hT hN
    linarith
  · -- upper
    have hc2 : (0 : ℝ) < c - p := by
      have : (p : ℝ) < c := hc
      linarith
    have hb : ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) ≤ Gp p (c - p) / p := by
      refine Real.tsum_le_of_sum_range_le hnn (fun N => ?_)
      have h1 := tail_upper p hc N
      have h3 : 0 ≤ Gp p (c - p + N) :=
        Gp_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      rw [le_div_iff₀ hpR]
      nlinarith
    rw [le_div_iff₀ hpR] at hb
    linarith

/-! ### Integer evaluation -/

/-- `∏_{i<p} (b + 2 i)`. -/
def rprod (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => rprod b p * (b + 2 * p)

theorem rprod_pos {b : ℕ} (hb : 0 < b) : ∀ p : ℕ, 0 < rprod b p
  | 0 => by simp [rprod]
  | p + 1 => by
    simp only [rprod]
    exact Nat.mul_pos (rprod_pos hb p) (by omega)

theorem prod_half (b : ℕ) : ∀ p : ℕ,
    ∏ i ∈ Finset.range p, ((b : ℝ) / 2 + i) = (rprod b p : ℝ) / 2 ^ p
  | 0 => by simp [rprod]
  | p + 1 => by
    rw [Finset.prod_range_succ, prod_half b p]
    simp only [rprod]
    push_cast
    field_simp
    try ring

theorem Gp_half (b p : ℕ) : Gp p ((b : ℝ) / 2) = 2 ^ p / (rprod b p : ℝ) := by
  unfold Gp
  rw [prod_half, inv_div]

/-- `Σ_{n<M} ⌊2^(72+s) / (2n+7)^s⌋`. -/
def plSum (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => plSum s n + 2 ^ (72 + s) / (2 * n + 7) ^ s

theorem nat_div_bounds (X Y : ℕ) (hY : 0 < Y) :
    ((X / Y : ℕ) : ℝ) ≤ (X : ℝ) / Y ∧ (X : ℝ) / Y < ((X / Y : ℕ) : ℝ) + 1 := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  refine ⟨Nat.cast_div_le, ?_⟩
  have h1 : (X : ℝ) = Y * ((X / Y : ℕ) : ℝ) + ((X % Y : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod X Y).symm
  have h2 : ((X % Y : ℕ) : ℝ) < Y := by exact_mod_cast Nat.mod_lt X hY
  rw [div_lt_iff₀ hYr]
  nlinarith

theorem term_eq (s n : ℕ) : (((n : ℝ) + 7 / 2)⁻¹) ^ s = 2 ^ s / ((2 * (n : ℝ) + 7)) ^ s := by
  have h1 : (2 * (n : ℝ) + 7) ≠ 0 := by positivity
  have h2 : (n : ℝ) + 7 / 2 ≠ 0 := by positivity
  have : ((n : ℝ) + 7 / 2)⁻¹ = 2 / (2 * (n : ℝ) + 7) := by
    field_simp
    try ring
  rw [this, div_pow]

theorem plSum_bounds (s M : ℕ) :
    (plSum s M : ℝ) ≤ 2 ^ 72 * ∑ n ∈ Finset.range M, (((n : ℝ) + 7 / 2)⁻¹) ^ s ∧
      2 ^ 72 * ∑ n ∈ Finset.range M, (((n : ℝ) + 7 / 2)⁻¹) ^ s ≤ (plSum s M : ℝ) + M := by
  induction M with
  | zero => simp [plSum]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hY : 0 < (2 * M + 7) ^ s := by positivity
    obtain ⟨b1, b2⟩ := nat_div_bounds (2 ^ (72 + s)) ((2 * M + 7) ^ s) hY
    have eT : ((2 ^ (72 + s) : ℕ) : ℝ) / (((2 * M + 7) ^ s : ℕ) : ℝ) =
        2 ^ 72 * (((M : ℝ) + 7 / 2)⁻¹) ^ s := by
      rw [term_eq]
      push_cast
      rw [pow_add]
      ring
    rw [eT] at b1 b2
    have e : plSum s (M + 1) = plSum s M + 2 ^ (72 + s) / (2 * M + 7) ^ s := rfl
    rw [e]
    push_cast
    push_cast at b1 b2
    obtain ⟨ih1, ih2⟩ := ih
    constructor <;> linarith

/-- Lower and upper integer bounds at scale `2^72` for `zT (p+1)`, with partial sum length `M`. -/
def zLo (p M : ℕ) : ℕ :=
  plSum (p + 1) M + 2 ^ (72 + p) / (p * rprod (2 * M + 7) p)

def zHi (p M : ℕ) : ℕ :=
  plSum (p + 1) M + M + (2 ^ (72 + p) / (p * rprod (2 * M + 7 - 2 * p) p) + 1)

def zOk (p M z : ℕ) : Bool :=
  decide (1 ≤ p) && decide (p ≤ M) && decide (z * 2 ^ 8 ≤ zLo p M) &&
    decide (zHi p M ≤ (z + 2 ^ 26) * 2 ^ 8)

theorem zT_enclose {p M z : ℕ} (h : zOk p M z = true) :
    (z : ℝ) / 2 ^ 64 ≤ zT (p + 1) ∧ zT (p + 1) ≤ ((z : ℝ) + 2 ^ 26) / 2 ^ 64 := by
  simp only [zOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hpM⟩, hlo⟩, hhi⟩ := h
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpM' : (p : ℝ) ≤ M := by exact_mod_cast hpM
  set c : ℝ := (M : ℝ) + 7 / 2 with hc
  have hcp : (p : ℝ) < c := by rw [hc]; linarith
  -- the tail sum
  have hsumm : Summable (fun n : ℕ => (((n : ℝ) + 7 / 2)⁻¹) ^ (p + 1)) := summable_zT (by omega)
  have hshift : Summable (fun n : ℕ => ((c + n)⁻¹) ^ (p + 1)) := by
    have := (summable_nat_add_iff M).mpr hsumm
    refine this.congr (fun n => ?_)
    beta_reduce
    have : (((n + M : ℕ) : ℝ) + 7 / 2) = c + n := by rw [hc]; push_cast; ring
    rw [this]
  have hsplit : zT (p + 1) = ∑ n ∈ Finset.range M, (((n : ℝ) + 7 / 2)⁻¹) ^ (p + 1) +
      ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) := by
    unfold zT
    rw [← hsumm.sum_add_tsum_nat_add M]
    congr 1
    refine tsum_congr (fun n => ?_)
    beta_reduce
    have : (((n + M : ℕ) : ℝ) + 7 / 2) = c + n := by rw [hc]; push_cast; ring
    rw [this]
  obtain ⟨tl, tu⟩ := tail_bounds p hp hcp hshift
  obtain ⟨pl1, pl2⟩ := plSum_bounds (p + 1) M
  have hb1 : 0 < 2 * M + 7 := by omega
  have hd1 : 0 < p * rprod (2 * M + 7) p := Nat.mul_pos hp (rprod_pos hb1 p)
  have hb2 : 0 < 2 * M + 7 - 2 * p := by omega
  have hd2 : 0 < p * rprod (2 * M + 7 - 2 * p) p := Nat.mul_pos hp (rprod_pos hb2 p)
  -- lower tail value
  have gl : Gp p c = 2 ^ p / (rprod (2 * M + 7) p : ℝ) := by
    have : c = ((2 * M + 7 : ℕ) : ℝ) / 2 := by rw [hc]; push_cast; ring
    rw [this, Gp_half]
  have gu : Gp p (c - p) = 2 ^ p / (rprod (2 * M + 7 - 2 * p) p : ℝ) := by
    have : c - p = ((2 * M + 7 - 2 * p : ℕ) : ℝ) / 2 := by
      rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Gp_half]
  obtain ⟨dl1, _⟩ := nat_div_bounds (2 ^ (72 + p)) (p * rprod (2 * M + 7) p) hd1
  obtain ⟨_, du2⟩ := nat_div_bounds (2 ^ (72 + p)) (p * rprod (2 * M + 7 - 2 * p) p) hd2
  have hrl : (0 : ℝ) < (rprod (2 * M + 7) p : ℝ) := by exact_mod_cast rprod_pos hb1 p
  have hru : (0 : ℝ) < (rprod (2 * M + 7 - 2 * p) p : ℝ) := by exact_mod_cast rprod_pos hb2 p
  have hp0 : (p : ℝ) ≠ 0 := hpR.ne'
  have hrl0 : (rprod (2 * M + 7) p : ℝ) ≠ 0 := hrl.ne'
  have hru0 : (rprod (2 * M + 7 - 2 * p) p : ℝ) ≠ 0 := hru.ne'
  have eL : (((2 ^ (72 + p) : ℕ) : ℝ)) / (((p * rprod (2 * M + 7) p : ℕ) : ℝ)) =
      2 ^ 72 * (Gp p c / p) := by
    rw [gl]; push_cast; rw [pow_add]; field_simp; try ring
  have eU : (((2 ^ (72 + p) : ℕ) : ℝ)) / (((p * rprod (2 * M + 7 - 2 * p) p : ℕ) : ℝ)) =
      2 ^ 72 * (Gp p (c - p) / p) := by
    rw [gu]; push_cast; rw [pow_add]; field_simp; try ring
  rw [eL] at dl1
  rw [eU] at du2
  have hlo' : ((z * 2 ^ 8 : ℕ) : ℝ) ≤ (zLo p M : ℝ) := by exact_mod_cast hlo
  have hhi' : (zHi p M : ℝ) ≤ (((z + 2 ^ 26) * 2 ^ 8 : ℕ) : ℝ) := by exact_mod_cast hhi
  have eLo : (zLo p M : ℝ) = (plSum (p + 1) M : ℝ) +
      ((2 ^ (72 + p) / (p * rprod (2 * M + 7) p) : ℕ) : ℝ) := by
    unfold zLo; rw [Nat.cast_add]
  have eHi : (zHi p M : ℝ) = (plSum (p + 1) M : ℝ) + M +
      (((2 ^ (72 + p) / (p * rprod (2 * M + 7 - 2 * p) p) : ℕ) : ℝ) + 1) := by
    unfold zHi; simp only [Nat.cast_add, Nat.cast_one]
  push_cast at hlo' hhi'
  rw [eLo] at hlo'
  rw [eHi] at hhi'
  have hG1 : Gp p c / p ≤ ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) := by
    rw [div_le_iff₀ hpR]; linarith
  have hG2 : ∑' n : ℕ, ((c + n)⁻¹) ^ (p + 1) ≤ Gp p (c - p) / p := by
    rw [le_div_iff₀ hpR]; linarith
  have h64 : (2 : ℝ) ^ 72 = 2 ^ 64 * 2 ^ 8 := by norm_num
  have hz1 : (0 : ℝ) < 2 ^ 64 := by positivity
  have h2p : (0 : ℝ) ≤ 2 ^ 72 := by positivity
  have k1 := mul_le_mul_of_nonneg_left hG1 h2p
  have k2 := mul_le_mul_of_nonneg_left hG2 h2p
  constructor
  · rw [div_le_iff₀ hz1, hsplit]
    linarith
  · rw [le_div_iff₀ hz1, hsplit]
    linarith

/-! ### `s = 2` -/

theorem zT_two : zT 2 = Real.pi ^ 2 / 2 - (4 + 4 / 9 + 4 / 25) := by
  have hz : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsm : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hz.summable
  have he : Summable (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) := by
    refine (hsm.mul_left (1 / 4)).congr (fun k => ?_)
    push_cast
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
      try ring
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
  have ho : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := hsm.comp_injective hinj
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he ho
  have hev : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℝ) ^ 2 = (1 / 4) * (Real.pi ^ 2 / 6) := by
    rw [← hz.tsum_eq, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    push_cast
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
      try ring
  rw [hev, hz.tsum_eq] at hsplit
  -- g m = ((m + 1/2)⁻¹)^2 = 4 / (2m+1)^2
  have hg : ∀ m : ℕ, (((m : ℝ) + 1 / 2)⁻¹) ^ 2 = 4 * (1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    push_cast
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    field_simp
    try ring
  have hgs : Summable (fun m : ℕ => (((m : ℝ) + 1 / 2)⁻¹) ^ 2) := by
    refine (ho.mul_left 4).congr (fun m => ?_)
    rw [hg]
  have hgt : ∑' m : ℕ, (((m : ℝ) + 1 / 2)⁻¹) ^ 2 = Real.pi ^ 2 / 2 := by
    have : ∑' m : ℕ, (((m : ℝ) + 1 / 2)⁻¹) ^ 2 = 4 * ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr hg
    rw [this]
    have : ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
    rw [this]
    ring
  have hsh := hgs.sum_add_tsum_nat_add 3
  rw [hgt] at hsh
  have hA : ∑ i ∈ Finset.range 3, (((i : ℝ) + 1 / 2)⁻¹) ^ 2 = 4 + 4 / 9 + 4 / 25 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have e : ∀ n : ℕ, (((n : ℝ) + 7 / 2)⁻¹) ^ 2 = ((((n + 3 : ℕ) : ℝ) + 1 / 2)⁻¹) ^ 2 := by
    intro n
    push_cast
    ring
  have hT : zT 2 = ∑' n : ℕ, ((((n + 3 : ℕ) : ℝ) + 1 / 2)⁻¹) ^ 2 := by
    unfold zT
    exact tsum_congr e
  rw [hT]
  linarith

theorem zT_two_enclose :
    ((6094024979545992968 : ℕ) : ℝ) / 2 ^ 64 ≤ zT 2 ∧
      zT 2 ≤ (((6094024979545992968 : ℕ) : ℝ) + 2 ^ 26) / 2 ^ 64 := by
  rw [zT_two]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp0 : (0 : ℝ) ≤ 3.14159265358979323846 := by norm_num
  have l1 : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 hp0 (by norm_num)
  have l2 : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  constructor
  · have : ((6094024979545992968 : ℕ) : ℝ) / 2 ^ 64 ≤
        (3.14159265358979323846 : ℝ) ^ 2 / 2 - (4 + 4 / 9 + 4 / 25) := by norm_num
    linarith
  · have : (3.14159265358979323847 : ℝ) ^ 2 / 2 - (4 + 4 / 9 + 4 / 25) ≤
        (((6094024979545992968 : ℕ) : ℝ) + 2 ^ 26) / 2 ^ 64 := by norm_num
    linarith

/-! ### The table -/

/-- `z_k` with `z_k/2^64 ≤ ζ(k+2, 7/2) ≤ (z_k + 2^26)/2^64`, `k = 0..9`. -/
def zTabZ : List ℕ :=
  [6094024979545992968, 998006224171226059, 216152333322952459, 52262700028711149,
    13381449315941882, 3544800826230286, 959750243718239, 263700895198246,
    73201144970796, 20469404494712]

theorem zTab_ok (k : ℕ) (hk : k < 10) :
    ((zTabZ.getD k 0 : ℕ) : ℝ) / 2 ^ 64 ≤ zT (k + 2) ∧
      zT (k + 2) ≤ (((zTabZ.getD k 0 : ℕ) : ℝ) + 2 ^ 26) / 2 ^ 64 := by
  interval_cases k
  · exact zT_two_enclose
  · exact zT_enclose (p := 2) (M := 10600) (z := 998006224171226059) (by decide +kernel)
  · exact zT_enclose (p := 3) (M := 1200) (z := 216152333322952459) (by decide +kernel)
  · exact zT_enclose (p := 4) (M := 320) (z := 52262700028711149) (by decide +kernel)
  · exact zT_enclose (p := 5) (M := 130) (z := 13381449315941882) (by decide +kernel)
  · exact zT_enclose (p := 6) (M := 64) (z := 3544800826230286) (by decide +kernel)
  · exact zT_enclose (p := 7) (M := 40) (z := 959750243718239) (by decide +kernel)
  · exact zT_enclose (p := 8) (M := 28) (z := 263700895198246) (by decide +kernel)
  · exact zT_enclose (p := 9) (M := 20) (z := 73201144970796) (by decide +kernel)
  · exact zT_enclose (p := 10) (M := 16) (z := 20469404494712) (by decide +kernel)

end CatalanCore.Uniform.Content.Generic.Eval
