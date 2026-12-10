module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!# DF05 pw-assemble: Taylor coefficients of analytic functions at `0`, by Big-O

`IsTaylor f c` : `f τ - Σ_{i<m} c_i τ^i = O(‖τ‖^m)` for every `m`. It determines `c` (`IsTaylor.unique`), is
closed under sums, products (Cauchy product) and powers, and holds for polynomials and for the Cauchy
series of a function analytic on a disc. This identifies the Taylor coefficients of the chart branch with the
formal recursion of `ChartRoot`, without any series-of-functions algebra.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology Asymptotics Finset

/-- `c` are the Taylor coefficients of `f` at `0`. -/
def IsTaylor (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ m : ℕ, (fun τ : ℂ => f τ - ∑ i ∈ range m, c i * τ ^ i) =O[𝓝 0] fun τ : ℂ => ‖τ‖ ^ m

theorem bigO_mul_pow {m i : ℕ} (c : ℂ) (h : m ≤ i) :
    (fun τ : ℂ => c * τ ^ i) =O[𝓝 0] fun τ : ℂ => ‖τ‖ ^ m := by
  refine Asymptotics.IsBigO.of_bound ‖c‖ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with τ hτ
  have h1 : ‖τ‖ ≤ 1 := (mem_ball_zero_iff.mp hτ).le
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) h1 h) (norm_nonneg _)

theorem IsTaylor.congr {f g : ℂ → ℂ} {c : ℕ → ℂ} (h : IsTaylor f c) (hfg : ∀ᶠ τ in 𝓝 (0 : ℂ), f τ = g τ) :
    IsTaylor g c := fun m =>
  (h m).congr' (hfg.mono fun τ hτ => by simp [hτ]) Filter.EventuallyEq.rfl

theorem IsTaylor.unique {f : ℂ → ℂ} {c d : ℕ → ℂ} (hc : IsTaylor f c) (hd : IsTaylor f d) : c = d := by
  classical
  by_contra hne
  have hex : ∃ n, c n ≠ d n := by
    by_contra h; push_neg at h; exact hne (funext h)
  have hn : c (Nat.find hex) ≠ d (Nat.find hex) := Nat.find_spec hex
  set n := Nat.find hex with hndef
  have hlt : ∀ i < n, c i = d i := fun i hi => by
    have := Nat.find_min hex hi; push_neg at this; exact this
  have h1 := (hd (n + 1)).sub (hc (n + 1))
  have h2 : (fun τ : ℂ => (c n - d n) * τ ^ n) =O[𝓝 0] fun τ : ℂ => ‖τ‖ ^ (n + 1) := by
    refine h1.congr_left fun τ => ?_
    have hs : ∑ i ∈ range n, c i * τ ^ i = ∑ i ∈ range n, d i * τ ^ i :=
      Finset.sum_congr rfl fun i hi => by rw [hlt i (Finset.mem_range.mp hi)]
    simp only [Finset.sum_range_succ]
    rw [hs]
    ring
  obtain ⟨C, hC⟩ := h2.bound
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖c n - d n‖ ≤ C * r := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := Complex.continuous_ofReal.tendsto 0
      simp only [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0'] at hr
    have hp : 0 < r ^ n := pow_pos hr0' n
    have : ‖c n - d n‖ * r ^ n ≤ C * r * r ^ n := by
      calc ‖c n - d n‖ * r ^ n ≤ C * r ^ (n + 1) := hr
        _ = C * r * r ^ n := by ring
    exact le_of_mul_le_mul_right this hp
  have hlim : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim hev
  simp only [mul_zero] at this
  exact hn (sub_eq_zero.mp (norm_le_zero_iff.mp this))

theorem isTaylor_poly (p : Polynomial ℂ) : IsTaylor (fun τ => p.eval τ) (fun n => p.coeff n) := by
  intro m
  set N := max (p.natDegree + 1) m with hN
  have hmN : m ≤ N := le_max_right _ _
  have key : ∀ τ : ℂ, p.eval τ - ∑ i ∈ range m, p.coeff i * τ ^ i =
      ∑ i ∈ Finset.Ico m N, p.coeff i * τ ^ i := by
    intro τ
    rw [Polynomial.eval_eq_sum_range' (n := N) (by omega), ← Finset.sum_range_add_sum_Ico _ hmN]
    ring
  have hs := Asymptotics.IsBigO.sum (l := 𝓝 (0 : ℂ)) (s := Finset.Ico m N)
    (A := fun i τ => p.coeff i * τ ^ i) (g := fun τ : ℂ => ‖τ‖ ^ m)
    (fun i hi => bigO_mul_pow (p.coeff i) (Finset.mem_Ico.mp hi).1)
  exact hs.congr_left fun τ => by simp only [Finset.sum_apply]; exact (key τ).symm

theorem IsTaylor.add {f g : ℂ → ℂ} {c d : ℕ → ℂ} (hf : IsTaylor f c) (hg : IsTaylor g d) :
    IsTaylor (fun τ => f τ + g τ) (fun n => c n + d n) := by
  intro m
  refine ((hf m).add (hg m)).congr_left fun τ => ?_
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem IsTaylor.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, IsTaylor (f i) (c i)) :
    IsTaylor (fun τ => ∑ i ∈ s, f i τ) (fun n => ∑ i ∈ s, c i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    simp only [Finset.sum_empty, zero_mul, sub_zero, Finset.sum_const_zero]
    exact Asymptotics.isBigO_zero _ _
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using this

theorem trunc_mul_trunc_eq (φ ψ : PowerSeries ℂ) (m : ℕ) :
    ∃ r : Polynomial ℂ, PowerSeries.trunc m φ * PowerSeries.trunc m ψ =
      PowerSeries.trunc m (φ * ψ) + Polynomial.X ^ m * r := by
  have hdvd : (Polynomial.X ^ m : Polynomial ℂ) ∣
      PowerSeries.trunc m φ * PowerSeries.trunc m ψ - PowerSeries.trunc m (φ * ψ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, PowerSeries.coeff_trunc, if_pos hd, PowerSeries.coeff_mul,
      sub_eq_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos (by omega)]
  obtain ⟨r, hr⟩ := hdvd
  exact ⟨r, by rw [← hr]; ring⟩

theorem eval_trunc (φ : PowerSeries ℂ) (m : ℕ) (τ : ℂ) :
    (PowerSeries.trunc m φ).eval τ = ∑ i ∈ range m, PowerSeries.coeff i φ * τ ^ i := by
  rw [PowerSeries.trunc_apply, Polynomial.eval_finsetSum, ← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial]

theorem IsTaylor.mul {f g : ℂ → ℂ} {φ ψ : PowerSeries ℂ} (hf : IsTaylor f fun n => PowerSeries.coeff n φ)
    (hg : IsTaylor g fun n => PowerSeries.coeff n ψ) :
    IsTaylor (fun τ => f τ * g τ) fun n => PowerSeries.coeff n (φ * ψ) := by
  intro m
  obtain ⟨r, hr⟩ := trunc_mul_trunc_eq φ ψ m
  set fm : ℂ → ℂ := fun τ => ∑ i ∈ range m, PowerSeries.coeff i φ * τ ^ i with hfm
  set gm : ℂ → ℂ := fun τ => ∑ i ∈ range m, PowerSeries.coeff i ψ * τ ^ i with hgm
  have hg0 : g =O[𝓝 0] fun _ : ℂ => (1 : ℝ) := by
    simpa using hg 0
  have hfm0 : fm =O[𝓝 0] fun _ : ℂ => (1 : ℝ) := by
    have := isTaylor_poly (PowerSeries.trunc m φ) 0
    simpa [hfm, eval_trunc] using this
  have hr0 : (fun τ : ℂ => r.eval τ) =O[𝓝 0] fun _ : ℂ => (1 : ℝ) := by
    simpa using isTaylor_poly r 0
  have hτm : (fun τ : ℂ => τ ^ m) =O[𝓝 0] fun τ : ℂ => ‖τ‖ ^ m := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun τ => ?_)
    simp
  have t1 := (hf m).mul hg0
  have t2 := hfm0.mul (hg m)
  have t3 := hτm.mul hr0
  simp only [mul_one, one_mul] at t1 t2 t3
  have hsum := (t1.add t2).add t3
  refine hsum.congr_left fun τ => ?_
  have hpoly := congrArg (fun p : Polynomial ℂ => p.eval τ) hr
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, eval_trunc] at hpoly
  simp only [hfm] at hpoly ⊢
  linear_combination -hpoly

theorem isTaylor_one : IsTaylor (fun _ => (1 : ℂ)) fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) := by
  have := isTaylor_poly 1
  simpa [PowerSeries.coeff_one, Polynomial.coeff_one, eq_comm] using this

theorem IsTaylor.pow {f : ℂ → ℂ} {φ : PowerSeries ℂ} (hf : IsTaylor f fun n => PowerSeries.coeff n φ)
    (k : ℕ) : IsTaylor (fun τ => f τ ^ k) fun n => PowerSeries.coeff n (φ ^ k) := by
  induction k with
  | zero => simpa using isTaylor_one
  | succ k ih =>
    have := ih.mul hf
    simpa [pow_succ] using this

theorem isTaylor_polySeries (p : Polynomial ℂ) :
    IsTaylor (fun τ => p.eval τ) fun n => PowerSeries.coeff n (p : PowerSeries ℂ) := by
  simpa [Polynomial.coeff_coe] using isTaylor_poly p

end CatalanCore.Uniform.Decay.Machine.Eval
