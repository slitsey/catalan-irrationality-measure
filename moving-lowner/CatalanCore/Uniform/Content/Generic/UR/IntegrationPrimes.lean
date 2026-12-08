module

public import CatalanCore.Uniform.Content.Generic.SmallPrimes
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationCells

@[expose] public section

/-!
# C44, prime sums to integrals over the classes (Theorem UR step 9)

* `cellCont_inv`: a density with `CellData` in `x` is `CellCont` in `u = 1/x` (C03's hypothesis).
* `integral_Ioi_comp_inv`: `∫_{u > a} Φ(1/u)/u² du = ∫_0^{1/a} Φ(x) dx`.
* `tendsto_logdiv`: `n⁻¹ Σ_{p ≤ n/a} log p / p → 0` (Chebyshev; absorbs the `O(1/x)` per-prime errors).
* `class_limit`: one unit class `r (M)`: the read-off exponents `c_p = n Φ(p/n) + O(n/p)` off the
  exceptional primes (`F`, `p² ≤ L n`), with `c_p log p ≤ C n log(n+1)` on them, give
  `n⁻² Σ_{p ≡ r} c_p log p → φ(M)⁻¹ ∫_0^{1/a} Φ` (C03 `prime_sum_to_integral_small_excluded`, C04).
* `ur_prime_limit`: all unit classes and the special primes `𝒮` (rates `c_p / n² → λ_p`):
  `n⁻² Σ_{p ≤ n/a} c_p log p → φ(M)⁻¹ Σ_r ∫ Φ_r + Σ_{p ∈ 𝒮} λ_p log p`.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology Interval

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Zeta5.Content CatalanCore.Zeta5.Sum


/-! ### From cells in `x` to `CellCont` in `u = 1/x` -/

lemma cellCont_inv {Φ : ℝ → ℝ} (cd : CellData Φ) {a B : ℝ} (ha : 0 < a) (hB : a ≤ B) :
    ∃ S : Finset ℝ, CellCont (fun u : ℝ => Φ (1 / u)) S a B := by
  have hB0 : 0 < B := lt_of_lt_of_le ha hB
  refine ⟨((cd.fin (1 / B) (1 / a) (by positivity)).toFinset).image (fun b => 1 / b), ?_⟩
  intro l r hl hlr hr hS
  have hl0 : 0 < l := lt_of_lt_of_le ha hl
  have hr0 : 0 < r := lt_trans hl0 hlr
  have h1r : 1 / r < 1 / l := one_div_lt_one_div_of_lt hl0 hlr
  obtain ⟨A, B', hAB⟩ := cd.affine (1 / r) (1 / l) (by positivity) h1r (by
    intro b hb hbo
    apply hS (1 / b)
    · refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨hb, ?_, ?_⟩
      · have : 1 / B ≤ 1 / r := one_div_le_one_div_of_le hr0 hr
        linarith [hbo.1]
      · have : 1 / l ≤ 1 / a := one_div_le_one_div_of_le ha hl
        linarith [hbo.2]
    · have hb0 : 0 < b := lt_trans (by positivity) hbo.1
      exact ⟨(lt_one_div hl0 hb0).mpr hbo.2, (one_div_lt hb0 hr0).mpr hbo.1⟩)
  refine ⟨fun u => (A : ℝ) + (B' : ℝ) * (1 / u), ?_, ?_⟩
  · refine continuousOn_const.add (continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_))
    intro x hx
    exact (lt_of_lt_of_le hl0 hx.1).ne'
  · intro u hu
    have hu0 : 0 < u := lt_trans hl0 hu.1
    exact hAB (1 / u) ⟨one_div_lt_one_div_of_lt hu0 hu.2, one_div_lt_one_div_of_lt hl0 hu.1⟩

/-! ### The change of variable `x = 1/u` -/

theorem integral_Ioi_comp_inv {a : ℝ} (ha : 0 < a) (Φ : ℝ → ℝ) :
    ∫ u in Ioi a, Φ (1 / u) / u ^ 2 = ∫ x in Ioo 0 (1 / a), Φ x := by
  have himg : (fun x : ℝ => x⁻¹) '' Ioi a = Ioo 0 (1 / a) := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < x := lt_trans ha hx
      refine ⟨by positivity, ?_⟩
      rw [one_div]; exact inv_strictAnti₀ ha hx
    · rintro ⟨h0, h1⟩
      refine ⟨y⁻¹, ?_, inv_inv y⟩
      rw [one_div] at h1
      exact (lt_inv_comm₀ ha h0).mpr h1
  have := integral_image_eq_integral_abs_deriv_smul (s := Ioi a) (f := fun x : ℝ => x⁻¹)
    (f' := fun x : ℝ => -(x ^ 2)⁻¹) measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (lt_trans ha hx).ne').hasDerivWithinAt)
    (fun x hx y hy hxy => by simpa using hxy) Φ
  rw [himg] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := lt_trans ha hu
  simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (u ^ 2)⁻¹), one_div]
  ring

/-! ### Primes up to `n/a` and the error sum `n⁻¹ Σ log p / p → 0` -/

/-- The primes `p ≤ n/a` (`x = p/n ≤ 1/a`). -/
noncomputable def primeWindow (a : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter Nat.Prime

lemma mem_primeWindow {a : ℝ} (ha : 0 < a) (n p : ℕ) :
    p ∈ primeWindow a n ↔ p.Prime ∧ (p : ℝ) ≤ n / a := by
  unfold primeWindow
  rw [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff (by positivity)).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp.pos, (Nat.le_floor_iff (by positivity)).mpr h⟩, hp⟩

lemma sum_log_window_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ p ∈ primeWindow a n, Real.log (p : ℝ) ≤ Real.log 4 * ((n : ℝ) / a) := by
  have := theta_le_linear (y := (n : ℝ) / a) (by positivity)
  exact this

lemma tendsto_logdiv {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (∑ p ∈ primeWindow a n, Real.log (p : ℝ) / p) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.log 4 / (a * ε))
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  set S : ℝ := ∑ p ∈ Finset.range (K + 1), Real.log (p : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  have hc : Real.log 4 / (a * K) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hK
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 N) hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : (N : ℝ) < n := by
    have : N < n := by omega
    exact_mod_cast this
  have hnn : 0 ≤ (∑ p ∈ primeWindow a n, Real.log (p : ℝ) / p) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun p _ => div_nonneg (Real.log_natCast_nonneg p)
      (Nat.cast_nonneg p))) hn0.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  -- the bound
  have hterm : ∀ p ∈ primeWindow a n, Real.log (p : ℝ) / p ≤
      (if p ≤ K then Real.log (p : ℝ) else 0) + Real.log (p : ℝ) / K := by
    intro p hp
    have hpp := ((mem_primeWindow ha n p).mp hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hlog := Real.log_natCast_nonneg p
    by_cases hpK : p ≤ K
    · rw [if_pos hpK]
      have : Real.log (p : ℝ) / p ≤ Real.log (p : ℝ) := div_le_self hlog hp1
      have : 0 ≤ Real.log (p : ℝ) / K := div_nonneg hlog hK0.le
      linarith
    · rw [if_neg hpK]
      have hKp : (K : ℝ) ≤ p := by exact_mod_cast (not_le.mp hpK).le
      have : Real.log (p : ℝ) / p ≤ Real.log (p : ℝ) / K :=
        div_le_div_of_nonneg_left hlog hK0 hKp
      linarith
  have h1 : ∑ p ∈ primeWindow a n, Real.log (p : ℝ) / p ≤
      S + (Real.log 4 * ((n : ℝ) / a)) / K := by
    calc ∑ p ∈ primeWindow a n, Real.log (p : ℝ) / p
        ≤ ∑ p ∈ primeWindow a n, ((if p ≤ K then Real.log (p : ℝ) else 0) + Real.log (p : ℝ) / K) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ primeWindow a n, (if p ≤ K then Real.log (p : ℝ) else 0)) +
            (∑ p ∈ primeWindow a n, Real.log (p : ℝ)) / K := by
          rw [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ S + (Real.log 4 * ((n : ℝ) / a)) / K := by
          refine add_le_add ?_ (div_le_div_of_nonneg_right (sum_log_window_le ha n) hK0.le)
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
  have h2 : (∑ p ∈ primeWindow a n, Real.log (p : ℝ) / p) / (n : ℝ) ≤
      S / n + Real.log 4 / (a * K) := by
    calc (∑ p ∈ primeWindow a n, Real.log (p : ℝ) / p) / (n : ℝ)
        ≤ (S + (Real.log 4 * ((n : ℝ) / a)) / K) / n :=
          div_le_div_of_nonneg_right h1 hn0.le
      _ = S / n + Real.log 4 / (a * K) := by field_simp
  have h3 : S / n < ε / 2 := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  linarith

/-! ### The squared error: `n⁻² Σ_{p² > L n} (n/p)² log p → 0` -/

lemma sum_inv_sq_Ioc (A : ℕ) (hA : 1 ≤ A) (N : ℕ) :
    ∑ m ∈ Finset.Ioc A N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / A := by
  have key : ∀ N, A ≤ N → ∑ m ∈ Finset.Ioc A N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / A - 1 / N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Ioc_succ_top hN]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hA hN
      have : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  by_cases h : A ≤ N
  · have := key N h
    have h0 : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity

lemma tendsto_log_sqrt_aux (a L : ℝ) (ha : 0 < a) (hL : 0 < L) :
    Tendsto (fun n : ℕ => max (Real.log ((n : ℝ) / a)) 0 / (⌊Real.sqrt (L * n)⌋₊ : ℝ)) atTop (𝓝 0) := by
  have hg : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hy : Tendsto (fun n : ℕ => (n : ℝ) / a) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const ha
  have hg2 := hg.comp hy
  have hK : Tendsto (fun n : ℕ => (2 / (Real.sqrt L * Real.sqrt a)) *
      (Real.log ((n : ℝ) / a) / ((n : ℝ) / a) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using hg2.const_mul (2 / (Real.sqrt L * Real.sqrt a))
  refine squeeze_zero' ?_ ?_ hK
  · filter_upwards with n; positivity
  · have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) / a := hy.eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, 4 ≤ L * n := by
      have : Tendsto (fun n : ℕ => L * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hL
      exact this.eventually_ge_atTop 4
    filter_upwards [h1, h2] with n hn1 hn2
    have hn0 : (0 : ℝ) < n := by
      by_contra h; push Not at h
      have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
      rw [this] at hn2; linarith
    have hlog : 0 ≤ Real.log ((n : ℝ) / a) := Real.log_nonneg hn1
    rw [max_eq_left hlog]
    have hsq : Real.sqrt (L * n) = Real.sqrt L * Real.sqrt a * ((n : ℝ) / a) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hL.le, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    have hs2 : 2 ≤ Real.sqrt (L * n) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt hn2
    have hfl : Real.sqrt (L * n) / 2 ≤ (⌊Real.sqrt (L * n)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt (L * n))
      linarith
    have hpos : 0 < Real.sqrt (L * n) / 2 := by linarith
    calc Real.log ((n : ℝ) / a) / (⌊Real.sqrt (L * n)⌋₊ : ℝ)
        ≤ Real.log ((n : ℝ) / a) / (Real.sqrt (L * n) / 2) :=
          div_le_div_of_nonneg_left hlog hpos hfl
      _ = (2 / (Real.sqrt L * Real.sqrt a)) * (Real.log ((n : ℝ) / a) / ((n : ℝ) / a) ^ (1 / 2 : ℝ)) := by
          rw [hsq]
          have : 0 < ((n : ℝ) / a) ^ (1 / 2 : ℝ) := by positivity
          field_simp

/-- the sum of `(n/p)² log p / n²` over the primes `L n < p² ≤ ...` of the window is small -/
lemma sq_window_sum_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (n : ℕ) (hA : 1 ≤ ⌊Real.sqrt (L * n)⌋₊)
    (W : Finset ℕ) (hW : ∀ p ∈ W, p.Prime ∧ (p : ℝ) ≤ n / a) :
    ∑ p ∈ W.filter (fun p : ℕ => L * n < (p : ℝ) ^ 2), Real.log (p : ℝ) / (p : ℝ) ^ 2 ≤
      max (Real.log ((n : ℝ) / a)) 0 / (⌊Real.sqrt (L * n)⌋₊ : ℝ) := by
  set A := ⌊Real.sqrt (L * n)⌋₊ with hAdef
  set N := ⌊(n : ℝ) / a⌋₊ with hN
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hsub : W.filter (fun p : ℕ => L * n < (p : ℝ) ^ 2) ⊆ Finset.Ioc A N := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpW, hpl⟩ := hp
    obtain ⟨hpp, hpa⟩ := hW p hpW
    rw [Finset.mem_Ioc]
    constructor
    · have h1 : Real.sqrt (L * n) < p := by
        rw [Real.sqrt_lt' (by exact_mod_cast hpp.pos)]; exact hpl
      have h2 : (A : ℝ) ≤ Real.sqrt (L * n) := Nat.floor_le (Real.sqrt_nonneg _)
      exact_mod_cast lt_of_le_of_lt h2 h1
    · exact (Nat.le_floor_iff (by positivity)).mpr hpa
  calc ∑ p ∈ W.filter (fun p : ℕ => L * n < (p : ℝ) ^ 2), Real.log (p : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ W.filter (fun p : ℕ => L * n < (p : ℝ) ^ 2),
          max (Real.log ((n : ℝ) / a)) 0 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpp, hpa⟩ := hW p (Finset.mem_filter.mp hp).1
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
        have hlp : Real.log p ≤ max (Real.log ((n : ℝ) / a)) 0 :=
          le_trans (Real.log_le_log (by linarith) hpa) (le_max_left _ _)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hlp (by positivity)
    _ ≤ ∑ p ∈ Finset.Ioc A N, max (Real.log ((n : ℝ) / a)) 0 * ((1 : ℝ) / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = max (Real.log ((n : ℝ) / a)) 0 * ∑ p ∈ Finset.Ioc A N, (1 : ℝ) / (p : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ max (Real.log ((n : ℝ) / a)) 0 * (1 / A) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc A hA N) (le_max_right _ _)
    _ = _ := by rw [mul_one_div]

/-! ### One residue class -/

/-- `n⁻² Σ_{p ≤ n/a, p ≡ r (M)} c_p log p`. -/
noncomputable def classSum (M : ℕ) (r : ZMod M) (a : ℝ) (cp : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod M) = r),
    cp n p * Real.log p) / (n : ℝ) ^ 2

theorem class_limit (M : ℕ) [NeZero M] {r : ZMod M} (hr : IsUnit r) {a : ℝ} (ha : 0 < a)
    {Φ : ℝ → ℝ} (cd : CellData Φ) {C₀ : ℝ}
    (hbd : ∀ x : ℝ, 0 < x → x ≤ 1 / a → |Φ x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {L C Berr : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hB : 0 ≤ Berr)
    (hbulk : ∀ n p : ℕ, p.Prime → p ∉ F → L * n < (p : ℝ) ^ 2 → (p : ℝ) ≤ n / a →
      (p : ZMod M) = r → |cp n p - n * Φ ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p) ^ 2)
    (hexc : ∀ n p : ℕ, p.Prime → (p ∈ F ∨ (p : ℝ) ^ 2 ≤ L * n) → (p : ℝ) ≤ n / a →
      |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    IntegrableOn (fun u : ℝ => Φ (1 / u) / u ^ 2) (Ioi a) ∧
      Tendsto (classSum M r a cp) atTop
        (𝓝 ((M.totient : ℝ)⁻¹ * ∫ x in Ioo 0 (1 / a), Φ x)) := by
  set H : ℝ → ℝ := fun u => u * Φ (1 / u) with hH
  have hcell : ∀ B : ℝ, a ≤ B → ∃ S : Finset ℝ, CellCont H S a B := by
    intro B hB'
    obtain ⟨S, hS⟩ := cellCont_inv cd ha hB'
    refine ⟨S, fun l r' hl hlr hr' hSS => ?_⟩
    obtain ⟨G, hG, hGe⟩ := hS l r' hl hlr hr' hSS
    exact ⟨fun u => u * G u, continuousOn_id.mul hG, fun x hx => by simp only [hH, hGe x hx]⟩
  have hbdH : ∀ x : ℝ, a ≤ x → |H x| ≤ C₀ * x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    have h1 : 1 / x ≤ 1 / a := one_div_le_one_div_of_le ha hx
    have := hbd (1 / x) (by positivity) h1
    simp only [hH, abs_mul, abs_of_pos hx0]
    nlinarith
  set E : ℕ → Finset ℕ := fun n => F ∪ smallPrimes L n with hE
  set w : ℕ → ℕ → ℝ := fun n p =>
    if (p : ℝ) ≤ n / a then (if p ∈ E n then cp n p else (n : ℝ) * Φ ((p : ℝ) / n)) else 0 with hw
  have hmain := prime_sum_to_integral_small_excluded M hr (H := H) (a := a) (C₀ := C₀) ha hcell hbdH
    w E F hF hL.le hC
    (by
      intro n p hp hpr hpa hpE
      simp only [hw, if_pos hpa, if_neg hpE, hH]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      rw [one_div_div]
      field_simp)
    (fun n => Finset.Subset.refl _)
    (by
      intro n p hp
      have hpp : p.Prime := by
        rcases Finset.mem_union.mp hp with h | h
        · exact hF p h
        · exact prime_of_mem_smallPrimes h
      have hbound := hexc n p hpp (by
        rcases Finset.mem_union.mp hp with h | h
        · exact Or.inl h
        · exact Or.inr ((mem_smallPrimes hL.le n p).mp h).2)
      by_cases hpa : (p : ℝ) ≤ n / a
      · simp only [hw, if_pos hpa, if_pos hp]
        exact hbound hpa
      · simp only [hw, if_neg hpa, abs_zero, zero_mul]
        have : 0 ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
        positivity)
  obtain ⟨hint, hlim⟩ := hmain
  have hfun : ∀ x ∈ Ioi a, H x / x ^ 3 = Φ (1 / x) / x ^ 2 := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    simp only [hH]; field_simp
  have hint' : IntegrableOn (fun u : ℝ => Φ (1 / u) / u ^ 2) (Ioi a) :=
    hint.congr_fun hfun measurableSet_Ioi
  refine ⟨hint', ?_⟩
  have hval : ∫ x in Ioi a, H x / x ^ 3 = ∫ x in Ioo 0 (1 / a), Φ x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfun]
    exact integral_Ioi_comp_inv ha Φ
  rw [hval] at hlim
  -- compare `classSum` with `psumTail`
  have hdiff : Tendsto (fun n : ℕ => classSum M r a cp n - psumTail M r w a n) atTop (𝓝 0) := by
    have hbd0 := (tendsto_log_sqrt_aux a L ha hL).const_mul Berr
    rw [mul_zero] at hbd0
    refine squeeze_zero_norm' ?_ hbd0
    have hevA : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊Real.sqrt (L * n)⌋₊ := by
      have : Tendsto (fun n : ℕ => L * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hL
      filter_upwards [this.eventually_ge_atTop 1] with n hn
      refine Nat.le_floor ?_
      simpa using Real.sqrt_le_sqrt hn
    filter_upwards [eventually_ge_atTop 1, hevA] with n hn hA
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs]
    unfold classSum psumTail
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
      ← Finset.sum_sub_distrib]
    set W := (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod M) = r) with hW
    have hWmem : ∀ p ∈ W, p.Prime ∧ (p : ℝ) ≤ n / a := by
      intro p hp
      rw [hW, Finset.mem_filter, Finset.mem_Ioc] at hp
      obtain ⟨⟨hp0, hpf⟩, hpp, _⟩ := hp
      exact ⟨hpp, (Nat.le_floor_iff (by positivity)).mp hpf⟩
    have hterm : ∀ p ∈ W, |cp n p * Real.log p - w n p * Real.log p| ≤
        if L * n < (p : ℝ) ^ 2 then Berr * ((n : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2)) else 0 := by
      intro p hp
      have hp' := hp
      rw [hW, Finset.mem_filter, Finset.mem_Ioc] at hp'
      obtain ⟨⟨hp0, hpf⟩, hpp, hpr⟩ := hp'
      have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
      have hpa : (p : ℝ) ≤ n / a := (Nat.le_floor_iff (by positivity)).mp hpf
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      by_cases hpE : p ∈ E n
      · simp only [hw, if_pos hpa, if_pos hpE, sub_self, abs_zero]
        split_ifs <;> positivity
      · simp only [hw, if_pos hpa, if_neg hpE]
        have hpF : p ∉ F := fun h => hpE (Finset.mem_union_left _ h)
        have hps : ¬ (p : ℝ) ^ 2 ≤ L * n := fun h =>
          hpE (Finset.mem_union_right _ ((mem_smallPrimes hL.le n p).mpr ⟨hpp, h⟩))
        rw [if_pos (not_le.mp hps)]
        have hb := hbulk n p hpp hpF (not_le.mp hps) hpa hpr
        rw [← sub_mul, abs_mul, abs_of_nonneg hlog]
        calc |cp n p - n * Φ ((p : ℝ) / n)| * Real.log p
            ≤ Berr * ((n : ℝ) / p) ^ 2 * Real.log p := mul_le_mul_of_nonneg_right hb hlog
          _ = Berr * ((n : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2)) := by field_simp
    calc |∑ p ∈ W, (cp n p * Real.log p - w n p * Real.log p)| / (n : ℝ) ^ 2
        ≤ (∑ p ∈ W, if L * n < (p : ℝ) ^ 2 then Berr * ((n : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2)) else 0)
            / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum hterm)) (by positivity)
      _ = Berr * ((n : ℝ) ^ 2 * ∑ p ∈ W.filter (fun p : ℕ => L * n < (p : ℝ) ^ 2),
            Real.log p / (p : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Berr * ∑ p ∈ W.filter (fun p : ℕ => L * n < (p : ℝ) ^ 2), Real.log p / (p : ℝ) ^ 2 := by
          field_simp
      _ ≤ Berr * (max (Real.log ((n : ℝ) / a)) 0 / (⌊Real.sqrt (L * n)⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sq_window_sum_le ha hL n hA W hWmem) hB
  have := hlim.add hdiff
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards with n
  ring

/-! ### All classes and the special primes -/

/-- `n⁻² Σ_{p ≤ n/a} c_p log p`: the normalised log-content of the read-off exponents `c_p`. -/
noncomputable def contentSum (a : ℝ) (cp : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ primeWindow a n, cp n p * Real.log p) / (n : ℝ) ^ 2

/-- The unit residue classes mod `M`. -/
noncomputable def unitClasses (M : ℕ) [NeZero M] : Finset (ZMod M) :=
  open Classical in Finset.univ.filter (fun r : ZMod M => IsUnit r)

lemma mem_unitClasses (M : ℕ) [NeZero M] (r : ZMod M) : r ∈ unitClasses M ↔ IsUnit r := by
  classical
  unfold unitClasses
  simp

theorem ur_prime_limit (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a)
    {Φ : ZMod M → ℝ → ℝ} (cds : ∀ r : ZMod M, IsUnit r → CellData (Φ r)) {C₀ : ℝ}
    (hbd : ∀ r : ZMod M, IsUnit r → ∀ x : ℝ, 0 < x → x ≤ 1 / a → |Φ r x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (𝒮 : Finset ℕ) (lam : ℕ → ℝ) (h𝒮 : ∀ p ∈ 𝒮, p.Prime)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ M → p ∈ 𝒮)
    (hlam : ∀ p ∈ 𝒮, Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 (lam p)))
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {L C Berr : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hB : 0 ≤ Berr)
    (hbulk : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → p ∉ F → L * n < (p : ℝ) ^ 2 → (p : ℝ) ≤ n / a →
      |cp n p - n * Φ (p : ZMod M) ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p) ^ 2)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → (p ∈ F ∨ (p : ℝ) ^ 2 ≤ L * n) → (p : ℝ) ≤ n / a →
      |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    (∀ r : ZMod M, IsUnit r → IntegrableOn (fun u : ℝ => Φ r (1 / u) / u ^ 2) (Ioi a)) ∧
      Tendsto (contentSum a cp) atTop
        (𝓝 ((M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (1 / a), Φ r x)) +
          ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ))) := by
  classical
  set cp' : ℕ → ℕ → ℝ := fun n p => if p ∈ 𝒮 then 0 else cp n p with hcp'
  have hcl : ∀ r : ZMod M, IsUnit r → IntegrableOn (fun u : ℝ => Φ r (1 / u) / u ^ 2) (Ioi a) ∧
      Tendsto (classSum M r a cp') atTop
        (𝓝 ((M.totient : ℝ)⁻¹ * ∫ x in Ioo 0 (1 / a), Φ r x)) := by
    intro r hr
    refine class_limit M hr ha (cds r hr) (hbd r hr) cp' (F ∪ 𝒮) (fun p hp => ?_) hL hC hB ?_ ?_
    · rcases Finset.mem_union.mp hp with h | h
      · exact hF p h
      · exact h𝒮 p h
    · intro n p hp hpF hps hpa hpr
      have hpS : p ∉ 𝒮 := fun h => hpF (Finset.mem_union_right _ h)
      have hpF' : p ∉ F := fun h => hpF (Finset.mem_union_left _ h)
      simp only [hcp', if_neg hpS]
      rw [← hpr]
      exact hbulk n p hp hpS hpF' hps hpa
    · intro n p hp hpFS hpa
      by_cases hpS : p ∈ 𝒮
      · simp only [hcp', if_pos hpS, abs_zero, zero_mul]
        have : 0 ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
        positivity
      · simp only [hcp', if_neg hpS]
        refine hexc n p hp hpS ?_ hpa
        rcases hpFS with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl h
          · exact absurd h hpS
        · exact Or.inr h
  refine ⟨fun r hr => (hcl r hr).1, ?_⟩
  -- the sum over the unit classes
  have hU : Tendsto (fun n : ℕ => ∑ r ∈ unitClasses M, classSum M r a cp' n) atTop
      (𝓝 (∑ r ∈ unitClasses M, (M.totient : ℝ)⁻¹ * ∫ x in Ioo 0 (1 / a), Φ r x)) :=
    tendsto_finsetSum _ (fun r hr => (hcl r ((mem_unitClasses M r).mp hr)).2)
  have hSp : Tendsto (fun n : ℕ => ∑ p ∈ 𝒮, (cp n p / (n : ℝ) ^ 2) * Real.log (p : ℝ)) atTop
      (𝓝 (∑ p ∈ 𝒮, lam p * Real.log (p : ℝ))) :=
    tendsto_finsetSum _ (fun p hp => (hlam p hp).mul_const _)
  have htot := hU.add hSp
  rw [← Finset.mul_sum] at htot
  refine htot.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ 𝒮, (p : ℝ) ≤ n / a :=
    (Filter.eventually_all_finset 𝒮).2 (fun p _ => by
      have : Tendsto (fun n : ℕ => (n : ℝ) / a) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const ha
      exact this.eventually_ge_atTop (p : ℝ))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  unfold contentSum
  have hSsub : 𝒮 ⊆ primeWindow a n := fun p hp =>
    (mem_primeWindow ha n p).mpr ⟨h𝒮 p hp, hn p hp⟩
  have e1 : ∑ p ∈ primeWindow a n, cp n p * Real.log (p : ℝ) =
      ∑ p ∈ primeWindow a n, cp' n p * Real.log (p : ℝ) + ∑ p ∈ 𝒮, cp n p * Real.log (p : ℝ) := by
    have h1 : ∀ p ∈ primeWindow a n, cp n p * Real.log (p : ℝ) =
        cp' n p * Real.log (p : ℝ) + (if p ∈ 𝒮 then cp n p * Real.log (p : ℝ) else 0) := by
      intro p _
      by_cases hp : p ∈ 𝒮
      · simp [hcp', hp]
      · simp [hcp', hp]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_filter]
    congr 2
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  have e2 : ∑ p ∈ primeWindow a n, cp' n p * Real.log (p : ℝ) =
      ∑ r ∈ unitClasses M, (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (p : ZMod M) = r), cp' n p * Real.log (p : ℝ)) := by
    have hz : ∀ p ∈ primeWindow a n, cp' n p * Real.log (p : ℝ) ≠ 0 → IsUnit (p : ZMod M) := by
      intro p hp hne
      have hpp := ((mem_primeWindow ha n p).mp hp).1
      by_cases hpS : p ∈ 𝒮
      · exact absurd (by simp [hcp', hpS]) hne
      · rw [ZMod.isUnit_iff_coprime]
        by_contra hcop
        exact hpS (hdvd p hpp (by
          by_contra hnd
          exact hcop ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd)))
    rw [← Finset.sum_filter_of_ne hz]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ => (p : ZMod M)) (t := unitClasses M)
      (fun p hp => (mem_unitClasses M _).mpr (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hru := (mem_unitClasses M r).mp hr
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [primeWindow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hp1, hp2⟩, _⟩, h⟩; exact ⟨hp1, hp2, h⟩
    · rintro ⟨hp1, hp2, h⟩; exact ⟨⟨⟨hp1, hp2⟩, by rw [h]; exact hru⟩, h⟩
  rw [e1, e2, add_div, Finset.sum_div]
  unfold classSum
  rw [Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  ring

end CatalanCore.Uniform.Content.Generic.UR
