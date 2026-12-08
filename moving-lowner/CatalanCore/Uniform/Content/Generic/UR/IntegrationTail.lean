module

public import CatalanCore.Uniform.Content.Generic.Eval.PsiTaylor
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SumOverResidueClass
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# C44, the tail (Theorem T part 3, schema §14): digamma and trigamma at rationals

`u = 1/x`.  `TailData φ K`: for `u = k + t`, `k ≥ K`, `t` between the rational piece ends `g_j`, the
density is `A(k) + B(k)/u` with `A(k) = aConst + aLin k` and `B(k) = bConst + bLin k + bQuad k²`
(the coefficients depend only on `k mod P` and the piece `j`).

* `psi1R` (trigamma = `deriv psiR`), `psi1R_hasSum`: `ψ′(y) = Σ_n 1/(n + y)²`.
* `hasSum_psi_combo`: a summable sum of simple and double poles `Σ_i c_i/(m+y_i) + d_i/(m+y_i)²`
  has `Σ c_i = 0` and sum `Σ_i (-c_i ψ(y_i) + d_i ψ′(y_i))` (Gauss' series, `psiR_hasSum`).
* `tail_integral_mem`: `∫_{u > K} φ(u)/u² du` (= `∫_0^{1/K} Φ dx`) lies in `closedForm`, the
  `ℚ`-span of `1`, `log q`, `ψ(r)`, `ψ′(r)` (`r` positive rationals).
`psiR x = (Complex.digamma x).re` as in `Eval/PsiTaylor` (C09).
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology Interval
open CatalanCore.Uniform.Content.Generic.Eval (psiR psiR_hasSum)

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Trigamma on the positive axis: the derivative of `psiR`. -/
noncomputable def psi1R (y : ℝ) : ℝ := deriv psiR y

lemma hasDerivAt_gauss_term (n : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z : ℝ => 1 / ((n : ℝ) + 1) - 1 / (z + n)) (1 / (z + n) ^ 2) z := by
  have hne : z + (n : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun z : ℝ => z + (n : ℝ)) 1 z := (hasDerivAt_id z).add_const _
  have h2 := h1.inv hne
  have h3 := (hasDerivAt_const z (1 / ((n : ℝ) + 1))).sub h2
  have e : (0 : ℝ) - -1 / (z + n) ^ 2 = 1 / (z + n) ^ 2 := by ring
  rw [e] at h3
  convert h3 using 1
  funext w
  simp [one_div]

lemma summable_inv_sq_add {c : ℝ} (hc : 0 < c) : Summable (fun n : ℕ => 1 / ((n : ℝ) + c) ^ 2) := by
  have := (Real.summable_one_div_nat_add_rpow c 2).mpr (by norm_num)
  refine this.congr (fun n => ?_)
  rw [abs_of_pos (by positivity), Real.rpow_two]

theorem psi1R_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + y) ^ 2) (psi1R y) := by
  have hu := summable_inv_sq_add (half_pos hy)
  have hyt : y ∈ Ioi (y / 2) := by simp only [mem_Ioi]; linarith
  have hd : HasDerivAt (fun z : ℝ => ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (z + n)))
      (∑' n : ℕ, 1 / (y + n) ^ 2) y := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (y / 2))
      (g := fun (n : ℕ) (z : ℝ) => 1 / ((n : ℝ) + 1) - 1 / (z + n))
      (g' := fun (n : ℕ) (z : ℝ) => 1 / (z + n) ^ 2)
      (u := fun n : ℕ => 1 / ((n : ℝ) + y / 2) ^ 2)
      hu isOpen_Ioi isPreconnected_Ioi
      (fun n z hz => hasDerivAt_gauss_term n (lt_trans (half_pos hy) hz))
      (fun n z hz => ?_) hyt (psiR_hasSum hy).summable hyt
    have hz' : y / 2 < z := hz
    have h0 : 0 < (n : ℝ) + y / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le (by linarith) 2)
  have hev : (fun z : ℝ => ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (z + n))) =ᶠ[𝓝 y]
      fun z : ℝ => psiR z + Real.eulerMascheroniConstant := by
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (psiR_hasSum hz).tsum_eq
  have hd2 : HasDerivAt psiR (∑' n : ℕ, 1 / (y + n) ^ 2) y := by
    have := hd.congr_of_eventuallyEq hev.symm
    simpa using this.sub_const Real.eulerMascheroniConstant
  have : psi1R y = ∑' n : ℕ, 1 / (y + n) ^ 2 := hd2.deriv
  rw [this]
  have hs : Summable (fun n : ℕ => 1 / (y + n) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hu
    have h0 : 0 < (n : ℝ) + y / 2 := by positivity
    rw [add_comm y]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le (by linarith) 2)
  have := hs.hasSum
  simpa [add_comm] using this

/-! ### Sums of simple and double poles -/

lemma tendsto_succ_div_add {y : ℝ} (hy : 0 < y) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + y)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (h0.const_mul (1 - y))
  simp only [mul_zero, add_zero] at h1
  refine h1.congr (fun m => ?_)
  have : (0 : ℝ) < (m : ℝ) + y := by positivity
  field_simp
  ring

theorem hasSum_psi_combo {ι : Type*} (s : Finset ι) (c d y : ι → ℝ) (hy : ∀ i ∈ s, 0 < y i)
    (f : ℕ → ℝ)
    (hf : ∀ m : ℕ, f m = ∑ i ∈ s, (c i / ((m : ℝ) + y i) + d i / ((m : ℝ) + y i) ^ 2))
    (hsum : Summable f) :
    ∑ i ∈ s, c i = 0 ∧
      HasSum f (∑ i ∈ s, (-(c i) * psiR (y i) + d i * psi1R (y i))) := by
  -- the double poles
  have hd : HasSum (fun m : ℕ => ∑ i ∈ s, d i / ((m : ℝ) + y i) ^ 2)
      (∑ i ∈ s, d i * psi1R (y i)) := by
    refine hasSum_sum (fun i hi => ?_)
    have := (psi1R_hasSum (hy i hi)).mul_left (d i)
    have e : (fun m : ℕ => d i / ((m : ℝ) + y i) ^ 2) = fun m : ℕ => d i * (1 / ((m : ℝ) + y i) ^ 2) := by
      funext m; rw [mul_one_div]
    rw [e]; exact this
  -- the simple poles
  set h : ℕ → ℝ := fun m => ∑ i ∈ s, c i / ((m : ℝ) + y i) with hh
  have hhf : ∀ m, h m = f m - ∑ i ∈ s, d i / ((m : ℝ) + y i) ^ 2 := by
    intro m; rw [hf m, hh]; simp only [Finset.sum_add_distrib]; ring
  have hhs : Summable h := by
    have := hsum.sub hd.summable
    exact this.congr (fun m => (hhf m).symm)
  have hS : ∑ i ∈ s, c i = 0 := by
    by_contra hne
    set S := ∑ i ∈ s, c i with hSdef
    have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * h m) atTop (𝓝 S) := by
      have : Tendsto (fun m : ℕ => ∑ i ∈ s, c i * (((m : ℝ) + 1) / ((m : ℝ) + y i))) atTop
          (𝓝 (∑ i ∈ s, c i * 1)) :=
        tendsto_finsetSum _ (fun i hi => (tendsto_succ_div_add (hy i hi)).const_mul (c i))
      simp only [mul_one] at this
      refine this.congr (fun m => ?_)
      rw [hh]; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have hSpos : 0 < |S| := abs_pos.mpr hne
    have hev : ∀ᶠ m : ℕ in atTop, |S| / 2 ≤ |((m : ℝ) + 1) * h m| := by
      have := hlim.abs
      filter_upwards [this.eventually (lt_mem_nhds (show |S| / 2 < |S| by linarith))] with m hm
      exact hm.le
    have hsm : Summable (fun m : ℕ => (|S| / 2) * (1 / ((m : ℝ) + 1))) := by
      refine Summable.of_norm_bounded_eventually (g := fun m => |h m|) hhs.abs ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hev] with m hm
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [abs_mul, abs_of_pos hm1] at hm
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [mul_one_div, div_le_iff₀ hm1]
      nlinarith
    have h2 : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
      have := hsm.mul_left (2 / |S|)
      refine this.congr (fun m => ?_)
      field_simp
    have h3 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa using h2
    exact Real.not_summable_one_div_natCast h3
  refine ⟨hS, ?_⟩
  have hc : HasSum h (∑ i ∈ s, -(c i) * psiR (y i)) := by
    have hx : HasSum (fun m : ℕ => ∑ i ∈ s, c i * (-(1 / ((m : ℝ) + 1) - 1 / (y i + m))))
        (∑ i ∈ s, c i * (-(psiR (y i) + Real.eulerMascheroniConstant))) := by
      refine hasSum_sum (fun i hi => ?_)
      exact ((psiR_hasSum (hy i hi)).neg).mul_left (c i)
    have e1 : (fun m : ℕ => ∑ i ∈ s, c i * (-(1 / ((m : ℝ) + 1) - 1 / (y i + m)))) = h := by
      funext m
      rw [hh]
      have : ∀ i ∈ s, c i * (-(1 / ((m : ℝ) + 1) - 1 / (y i + m))) =
          c i / ((m : ℝ) + y i) - c i * (1 / ((m : ℝ) + 1)) := by
        intro i _
        rw [add_comm (y i) (m : ℝ)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hS]; ring
    have e2 : ∑ i ∈ s, c i * (-(psiR (y i) + Real.eulerMascheroniConstant)) =
        ∑ i ∈ s, -(c i) * psiR (y i) := by
      have : ∀ i ∈ s, c i * (-(psiR (y i) + Real.eulerMascheroniConstant)) =
          -(c i) * psiR (y i) - c i * Real.eulerMascheroniConstant := by
        intro i _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hS]; ring
    rw [e1, e2] at hx
    exact hx
  have := hc.add hd
  rw [← Finset.sum_add_distrib] at this
  have e : f = fun b => h b + ∑ i ∈ s, d i / ((b : ℝ) + y i) ^ 2 := by
    funext m; rw [hhf m]; ring
  rw [e]; exact this

/-! ### Tail data and the integral over one period -/

/-- The closed-form ring of C44: `ℚ + Σ ℚ log q + ℚ·(ψ and ψ′ at positive rationals)`,
as a `ℚ`-submodule of `ℝ`. -/
noncomputable def closedForm : Submodule ℚ ℝ :=
  Submodule.span ℚ ({1} ∪ Set.range (fun q : ℕ => Real.log (q : ℝ)) ∪
    {x | ∃ r : ℚ, 0 < r ∧ x = psiR (r : ℝ)} ∪ {x | ∃ r : ℚ, 0 < r ∧ x = psi1R (r : ℝ)})

lemma one_mem_closedForm : (1 : ℝ) ∈ closedForm :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl)))

lemma log_mem_closedForm (q : ℕ) : Real.log (q : ℝ) ∈ closedForm :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨q, rfl⟩)))

lemma rat_mul_mem_closedForm (q : ℚ) {x : ℝ} (hx : x ∈ closedForm) : (q : ℝ) * x ∈ closedForm := by
  have := Submodule.smul_mem closedForm q hx
  rwa [Rat.smul_def] at this

lemma rat_mem_closedForm (q : ℚ) : (q : ℝ) ∈ closedForm := by
  simpa using rat_mul_mem_closedForm q one_mem_closedForm

lemma psi_mem_closedForm {r : ℚ} (hr : 0 < r) : psiR (r : ℝ) ∈ closedForm :=
  Submodule.subset_span (Or.inl (Or.inr ⟨r, hr, rfl⟩))

lemma psi1_mem_closedForm {r : ℚ} (hr : 0 < r) : psi1R (r : ℝ) ∈ closedForm :=
  Submodule.subset_span (Or.inr ⟨r, hr, rfl⟩)

/-- **Tail data** (Theorem T, schema §14).  `φ` is the density as a function of `u = 1/x`.  For
`u = k + t`, `k ≥ K`, `t ∈ (g_j, g_{j+1})` the density is `A(k) + B(k)/u`, with `A(k)` of degree
`≤ 1` and `B(k)` of degree `≤ 2` in `k`, whose coefficients depend only on `k mod P` and the piece
`j`; the piece ends `g_j` are rational and do not depend on `k` (Lemma T1 and the decisions of
Theorem T(1)). -/
structure TailData (φ : ℝ → ℝ) (K : ℕ) where
  P : ℕ
  P_pos : 0 < P
  pieces : ℕ
  pieces_pos : 0 < pieces
  g : ℕ → ℚ
  g_zero : g 0 = 0
  g_end : g pieces = 1
  g_lt : ∀ j < pieces, g j < g (j + 1)
  aConst : ℕ → ℕ → ℚ
  aLin : ℕ → ℕ → ℚ
  bConst : ℕ → ℕ → ℚ
  bLin : ℕ → ℕ → ℚ
  bQuad : ℕ → ℕ → ℚ
  cov : ∀ k : ℕ, K ≤ k → ∀ j < pieces, ∀ t : ℝ, (g j : ℝ) < t → t < (g (j + 1) : ℝ) →
    φ ((k : ℝ) + t) = ((aConst (k % P) j : ℝ) + (aLin (k % P) j : ℝ) * k) +
      ((bConst (k % P) j : ℝ) + (bLin (k % P) j : ℝ) * k + (bQuad (k % P) j : ℝ) * (k : ℝ) ^ 2) /
        ((k : ℝ) + t)

lemma TailData.g_nonneg {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) :
    ∀ j, j ≤ td.pieces → 0 ≤ td.g j := by
  intro j
  induction j with
  | zero => intro _; simp [td.g_zero]
  | succ n ih =>
    intro h
    have := td.g_lt n (by omega)
    have := ih (by omega)
    linarith

/-- One piece: `∫_c^d φ/u² = α (1/c - 1/d) + (β/2)(1/c² - 1/d²)` when `φ = α + β/u` on `(c, d)`. -/
lemma piece_integral {φ : ℝ → ℝ} {c d α β : ℝ} (hc : 0 < c) (hcd : c < d)
    (h : ∀ u ∈ Ioo c d, φ u = α + β / u) :
    ∫ u in c..d, φ u / u ^ 2 = α * (1 / c - 1 / d) + β / 2 * (1 / c ^ 2 - 1 / d ^ 2) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc c d := by
    rw [Set.uIcc_of_le hcd.le]; intro hh; linarith [hh.1]
  have hae : ∀ᵐ u : ℝ, u ∈ Ι c d → φ u / u ^ 2 = α * u ^ (-2 : ℤ) + β * u ^ (-3 : ℤ) := by
    have : ∀ᵐ u : ℝ, u ≠ d := by
      rw [ae_iff]; simp
    filter_upwards [this] with u hu hmem
    rw [Set.uIoc_of_le hcd.le] at hmem
    have huo : u ∈ Ioo c d := ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
    have hu0 : 0 < u := lt_trans hc huo.1
    rw [h u huo]
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    field_simp
  rw [intervalIntegral.integral_congr_ae hae]
  have i1 : IntervalIntegrable (fun u : ℝ => u ^ (-2 : ℤ)) volume c d :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h0)
  have i2 : IntervalIntegrable (fun u : ℝ => u ^ (-3 : ℤ)) volume c d :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr h0)
  rw [intervalIntegral.integral_add (i1.const_mul α) (i2.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zpow (Or.inr ⟨by norm_num, h0⟩), integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  have hd0 : d ≠ 0 := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  simp only [show (-2 : ℤ) + 1 = -1 by norm_num, show (-3 : ℤ) + 1 = -2 by norm_num, zpow_neg,
    zpow_one, zpow_ofNat]
  push_cast
  field_simp
  ring

/-- The integral of `φ/u²` over the period `[k, k+1]`. -/
noncomputable def periodInt (φ : ℝ → ℝ) (k : ℕ) : ℝ := ∫ u in (k : ℝ)..((k : ℝ) + 1), φ u / u ^ 2

/-- The piece value `α(1/c - 1/d) + (β/2)(1/c² - 1/d²)`. -/
noncomputable def TailData.pieceVal {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (k j : ℕ) : ℝ :=
  ((td.aConst (k % td.P) j : ℝ) + (td.aLin (k % td.P) j : ℝ) * k) *
      (1 / ((k : ℝ) + td.g j) - 1 / ((k : ℝ) + td.g (j + 1))) +
    ((td.bConst (k % td.P) j : ℝ) + (td.bLin (k % td.P) j : ℝ) * k +
        (td.bQuad (k % td.P) j : ℝ) * (k : ℝ) ^ 2) / 2 *
      (1 / ((k : ℝ) + td.g j) ^ 2 - 1 / ((k : ℝ) + td.g (j + 1)) ^ 2)

lemma period_eq_pieces {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (hK : 1 ≤ K)
    (hint : IntegrableOn (fun u => φ u / u ^ 2) (Ioi (K : ℝ))) {k : ℕ} (hk : K ≤ k) :
    periodInt φ k = ∑ j ∈ Finset.range td.pieces, td.pieceVal k j := by
  have hkR : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hint' : ∀ j ∈ Finset.range td.pieces, IntervalIntegrable (fun u : ℝ => φ u / u ^ 2) volume
      ((k : ℝ) + td.g j) ((k : ℝ) + td.g (j + 1)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 := td.g_lt j hj'
    have h0 := td.g_nonneg j hj'.le
    have h1' : ((td.g j : ℚ) : ℝ) < td.g (j + 1) := by exact_mod_cast h1
    have h0' : (0 : ℝ) ≤ td.g j := by exact_mod_cast h0
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine hint.mono_set (fun u hu => ?_)
    show (K : ℝ) < u
    linarith [hu.1]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun u : ℝ => φ u / u ^ 2) (a := fun j : ℕ => (k : ℝ) + td.g j) (n := td.pieces)
    (fun j hj => hint' j (Finset.mem_range.mpr hj))
  have e0 : (k : ℝ) + ((td.g 0 : ℚ) : ℝ) = k := by simp [td.g_zero]
  have e1 : (k : ℝ) + ((td.g td.pieces : ℚ) : ℝ) = (k : ℝ) + 1 := by simp [td.g_end]
  simp only [e0, e1] at hsum
  unfold periodInt
  rw [← hsum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have h1 := td.g_lt j hj'
  have h0 := td.g_nonneg j hj'.le
  have h1' : ((td.g j : ℚ) : ℝ) < td.g (j + 1) := by exact_mod_cast h1
  have h0' : (0 : ℝ) ≤ td.g j := by exact_mod_cast h0
  have := piece_integral (φ := φ) (c := (k : ℝ) + td.g j) (d := (k : ℝ) + td.g (j + 1))
    (α := (td.aConst (k % td.P) j : ℝ) + (td.aLin (k % td.P) j : ℝ) * k)
    (β := (td.bConst (k % td.P) j : ℝ) + (td.bLin (k % td.P) j : ℝ) * k +
        (td.bQuad (k % td.P) j : ℝ) * (k : ℝ) ^ 2) (by linarith) (by linarith) (by
      intro u hu
      have := td.cov k hk j hj' (u - k) (by linarith [hu.1]) (by linarith [hu.2])
      rw [show (k : ℝ) + (u - k) = u by ring] at this
      exact this)
  rw [this]
  rfl

/-- Partial fractions of one piece (algebra only). -/
lemma piece_pf (P k0 m : ℝ) (hP : 0 < P) (e e' a0 a1 b0 b1 b2 : ℝ)
    (hc : 0 < k0 + P * m + e) (hd : 0 < k0 + P * m + e') :
    (a0 + a1 * (k0 + P * m)) * (1 / (k0 + P * m + e) - 1 / (k0 + P * m + e')) +
      (b0 + b1 * (k0 + P * m) + b2 * (k0 + P * m) ^ 2) / 2 *
        (1 / (k0 + P * m + e) ^ 2 - 1 / (k0 + P * m + e') ^ 2) =
    ((a0 - a1 * e + (b1 - 2 * b2 * e) / 2) / P / (m + (k0 + e) / P) +
        ((b0 - b1 * e + b2 * e ^ 2) / 2) / P ^ 2 / (m + (k0 + e) / P) ^ 2) +
      (-(a0 - a1 * e' + (b1 - 2 * b2 * e') / 2) / P / (m + (k0 + e') / P) +
        -((b0 - b1 * e' + b2 * e' ^ 2) / 2) / P ^ 2 / (m + (k0 + e') / P) ^ 2) := by
  have hc' : k0 + P * m + e ≠ 0 := hc.ne'
  have hd' : k0 + P * m + e' ≠ 0 := hd.ne'
  have h1 : m + (k0 + e) / P = (k0 + P * m + e) / P := by field_simp; ring
  have h2 : m + (k0 + e') / P = (k0 + P * m + e') / P := by field_simp; ring
  rw [h1, h2]
  field_simp
  ring

/-- Simple-pole coefficient at the end `e` of piece `j` (residue class `r`). -/
def TailData.endC1 {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (r j : ℕ) (e : ℚ) : ℚ :=
  td.aConst r j - td.aLin r j * e + (td.bLin r j - 2 * td.bQuad r j * e) / 2

/-- Double-pole coefficient at the end `e` of piece `j` (residue class `r`). -/
def TailData.endC2 {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (r j : ℕ) (e : ℚ) : ℚ :=
  (td.bConst r j - td.bLin r j * e + td.bQuad r j * e ^ 2) / 2

lemma class_sum {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (hK : 1 ≤ K)
    (hint : IntegrableOn (fun u => φ u / u ^ 2) (Ioi (K : ℝ))) {k0 : ℕ} (hk0 : K ≤ k0)
    (hsum : Summable (fun m : ℕ => periodInt φ (k0 + td.P * m))) :
    ∃ w ∈ closedForm, HasSum (fun m : ℕ => periodInt φ (k0 + td.P * m)) w := by
  have hP : (0 : ℝ) < td.P := by exact_mod_cast td.P_pos
  have hk0R : (1 : ℝ) ≤ k0 := by
    have : 1 ≤ k0 := le_trans hK hk0
    exact_mod_cast this
  have hgnn : ∀ i : ℕ × ℕ, i ∈ Finset.range td.pieces ×ˢ Finset.range 2 →
      0 ≤ td.g (i.1 + i.2) := by
    intro i hi
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
    exact td.g_nonneg _ (by omega)
  have hy : ∀ i ∈ Finset.range td.pieces ×ˢ Finset.range 2,
      0 < (((k0 + td.g (i.1 + i.2)) / td.P : ℚ) : ℝ) := by
    intro i hi
    have h0 := hgnn i hi
    have h0' : (0 : ℝ) ≤ ((td.g (i.1 + i.2) : ℚ) : ℝ) := by exact_mod_cast h0
    push_cast
    positivity
  have key := hasSum_psi_combo (Finset.range td.pieces ×ˢ Finset.range 2)
    (fun i => (((-1) ^ i.2 * td.endC1 (k0 % td.P) i.1 (td.g (i.1 + i.2)) / td.P : ℚ) : ℝ))
    (fun i => (((-1) ^ i.2 * td.endC2 (k0 % td.P) i.1 (td.g (i.1 + i.2)) / td.P ^ 2 : ℚ) : ℝ))
    (fun i => (((k0 + td.g (i.1 + i.2)) / td.P : ℚ) : ℝ)) hy
    (fun m : ℕ => periodInt φ (k0 + td.P * m)) ?_ hsum
  · refine ⟨_, ?_, key.2⟩
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have h1 := rat_mul_mem_closedForm (-((-1) ^ i.2 * td.endC1 (k0 % td.P) i.1 (td.g (i.1 + i.2)) / td.P))
      (psi_mem_closedForm (r := (k0 + td.g (i.1 + i.2)) / td.P) (by
        have h0 := hgnn i hi
        have : (0 : ℚ) < k0 := by exact_mod_cast (lt_of_lt_of_le one_pos (le_trans hK hk0))
        have hPq : (0 : ℚ) < td.P := by exact_mod_cast td.P_pos
        positivity))
    have h2 := rat_mul_mem_closedForm ((-1) ^ i.2 * td.endC2 (k0 % td.P) i.1 (td.g (i.1 + i.2)) / td.P ^ 2)
      (psi1_mem_closedForm (r := (k0 + td.g (i.1 + i.2)) / td.P) (by
        have h0 := hgnn i hi
        have : (0 : ℚ) < k0 := by exact_mod_cast (lt_of_lt_of_le one_pos (le_trans hK hk0))
        have hPq : (0 : ℚ) < td.P := by exact_mod_cast td.P_pos
        positivity))
    have := Submodule.add_mem _ h1 h2
    push_cast at this ⊢
    exact this
  · intro m
    have hkm : K ≤ k0 + td.P * m := le_trans hk0 (Nat.le_add_right _ _)
    rw [period_eq_pieces td hK hint hkm]
    have hmod : (k0 + td.P * m) % td.P = k0 % td.P := Nat.add_mul_mod_self_left _ _ _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have h0 := td.g_nonneg j hj'.le
    have h1 := td.g_nonneg (j + 1) hj'
    have h0' : (0 : ℝ) ≤ td.g j := by exact_mod_cast h0
    have h1' : (0 : ℝ) ≤ td.g (j + 1) := by exact_mod_cast h1
    have := piece_pf (td.P : ℝ) (k0 : ℝ) (m : ℝ) hP (td.g j) (td.g (j + 1))
      (td.aConst (k0 % td.P) j) (td.aLin (k0 % td.P) j) (td.bConst (k0 % td.P) j)
      (td.bLin (k0 % td.P) j) (td.bQuad (k0 % td.P) j)
      (by positivity) (by positivity)
    simp only [TailData.pieceVal, hmod, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      TailData.endC1, TailData.endC2]
    push_cast at this ⊢
    simp only [pow_zero, pow_one, one_mul, add_zero, neg_one_mul]
    linear_combination this

lemma iUnion_Ioc_nat (K : ℕ) :
    (⋃ i : ℕ, Ioc (((K + i : ℕ) : ℝ)) (((K + i : ℕ) : ℝ) + 1)) = Ioi (K : ℝ) := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨i, h1, _⟩
    have : (K : ℝ) ≤ ((K + i : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  · intro hx
    have hx0 : 0 ≤ x - K := by linarith
    have hpos : 0 < ⌈x - K⌉₊ := Nat.ceil_pos.mpr (by linarith)
    refine ⟨⌈x - K⌉₊ - 1, ?_, ?_⟩
    · have h1 := Nat.ceil_lt_add_one hx0
      have h2 : (((⌈x - K⌉₊ - 1 : ℕ)) : ℝ) = (⌈x - K⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      push_cast
      rw [h2]
      linarith
    · have h1 := Nat.le_ceil (x - K)
      have h2 : (((⌈x - K⌉₊ - 1 : ℕ)) : ℝ) = (⌈x - K⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      push_cast
      rw [h2]
      linarith

/-- **Theorem T, part 3 (tail sum).**  The tail integral `∫_{u > K} φ(u)/u² du` (in `x = 1/u`:
`∫_0^{1/K} φ dx`) of tail data lies in `ℚ + Σ ℚ ψ(r) + Σ ℚ ψ′(r)` (`r` positive rationals). -/
theorem tail_integral_mem {φ : ℝ → ℝ} {K : ℕ} (td : TailData φ K) (hK : 1 ≤ K)
    (hint : IntegrableOn (fun u => φ u / u ^ 2) (Ioi (K : ℝ))) :
    ∫ u in Ioi (K : ℝ), φ u / u ^ 2 ∈ closedForm := by
  haveI : NeZero td.P := ⟨td.P_pos.ne'⟩
  have hHS : HasSum (fun i : ℕ => periodInt φ (K + i)) (∫ u in Ioi (K : ℝ), φ u / u ^ 2) := by
    have hm : ∀ i : ℕ, MeasurableSet (Ioc (((K + i : ℕ) : ℝ)) (((K + i : ℕ) : ℝ) + 1)) :=
      fun i => measurableSet_Ioc
    have hd : Pairwise (Function.onFun Disjoint
        (fun i : ℕ => Ioc (((K + i : ℕ) : ℝ)) (((K + i : ℕ) : ℝ) + 1))) := by
      intro i j hij
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with h | h
      · have : ((K + i : ℕ) : ℝ) + 1 ≤ ((K + j : ℕ) : ℝ) := by
          push_cast
          have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          linarith
        linarith [hxi.2, hxj.1]
      · have : ((K + j : ℕ) : ℝ) + 1 ≤ ((K + i : ℕ) : ℝ) := by
          push_cast
          have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
          linarith
        linarith [hxj.2, hxi.1]
    have := hasSum_integral_iUnion (μ := volume) (f := fun u : ℝ => φ u / u ^ 2) hm hd
      (by rw [iUnion_Ioc_nat]; exact hint)
    rw [iUnion_Ioc_nat] at this
    have e : (fun i : ℕ => periodInt φ (K + i)) = fun n : ℕ =>
        ∫ x in Ioc (((K + n : ℕ) : ℝ)) (((K + n : ℕ) : ℝ) + 1), φ x / x ^ 2 := by
      funext n
      unfold periodInt
      rw [intervalIntegral.integral_of_le (by linarith)]
    rw [e]; exact this
  have hres := Nat.sumByResidueClasses hHS.summable td.P
  rw [← hHS.tsum_eq, hres]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  have hinj : Function.Injective (fun m : ℕ => j.val + td.P * m) := by
    intro a b hab
    have : td.P * a = td.P * b := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_left td.P_pos this
  have hs : Summable (fun m : ℕ => periodInt φ (K + j.val + td.P * m)) := by
    have := hHS.summable.comp_injective hinj
    refine this.congr (fun m => ?_)
    simp only [Function.comp, add_assoc]
  obtain ⟨w, hw, hws⟩ := class_sum td hK hint (k0 := K + j.val) (by omega) hs
  have : ∑' m : ℕ, periodInt φ (K + (j.val + td.P * m)) = w := by
    rw [← hws.tsum_eq]
    refine tsum_congr (fun m => ?_)
    rw [add_assoc]
  rw [this]
  exact hw

end CatalanCore.Uniform.Content.Generic.UR
