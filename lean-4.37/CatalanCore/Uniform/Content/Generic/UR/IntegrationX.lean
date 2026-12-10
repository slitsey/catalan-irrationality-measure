module

public import CatalanCore.Uniform.Content.Generic.UR.Integration

@[expose] public section

/-!
# C44 `ur_integration` with a per-`n` exceptional set `X n`

`ur_integration_X`: `ur_integration` with the pointwise bulk bound allowed to fail on a set `X n` of at most
`cX` primes for each `n` (the primes `p` with `p/n` a break point, where a degenerate type interval can hold a
label exactly; see `UR/DensityCap` and CONTENT-DENSITY NOTES).  On `X n` only the size bound
`|c_p| log p ≤ C n log(n+1)` is used.  Proof: apply `ur_integration` to `n Φ(p/n)` on `X n`, and squeeze the
difference of the content sums.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology Interval

namespace CatalanCore.Uniform.Content.Generic.UR

lemma log_le_mul_log_succ {xmax : ℝ} {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hpx : p ≤ n * xmax) :
    Real.log p ≤ (1 + Real.log (max xmax 1) / Real.log 2) * Real.log ((n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < max xmax 1 := lt_max_of_lt_right one_pos
  have h1 : p ≤ ((n : ℝ) + 1) * max xmax 1 := by
    have : (n : ℝ) * xmax ≤ ((n : ℝ) + 1) * max xmax 1 := by
      have a : xmax ≤ max xmax 1 := le_max_left _ _
      have b : (n : ℝ) * xmax ≤ (n : ℝ) * max xmax 1 := mul_le_mul_of_nonneg_left a (by positivity)
      nlinarith [le_max_right xmax 1]
    linarith
  have h2 : Real.log p ≤ Real.log ((n : ℝ) + 1) + Real.log (max xmax 1) := by
    rw [← Real.log_mul (by positivity) hx0.ne']
    exact Real.log_le_log (by linarith) h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : 0 ≤ Real.log (max xmax 1) := Real.log_nonneg (le_max_right _ _)
  have h5 : Real.log (max xmax 1) ≤ Real.log (max xmax 1) / Real.log 2 * Real.log ((n : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left h3 h4
  nlinarith

lemma tendsto_log_succ_div_nat :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Function.comp, id]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    calc Real.log ((n : ℝ) + 1) ≤ Real.log (n * 2) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log n + Real.log 2 := Real.log_mul (by linarith) (by norm_num)
      _ ≤ Real.log n + 1 := by
          have := Real.log_two_lt_d9; linarith

theorem ur_integration_X (M : ℕ) [NeZero M] {xmax : ℚ} (hx : 0 < xmax) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : 1 / (K : ℚ) ≤ xmax)
    {Φ : ZMod M → ℝ → ℝ} (cds : ∀ r : ZMod M, IsUnit r → CellData (Φ r))
    (tds : ∀ r : ZMod M, IsUnit r → TailData (fun u : ℝ => Φ r (1 / u)) K) {C₀ : ℝ}
    (hbd : ∀ r : ZMod M, IsUnit r → ∀ x : ℝ, 0 < x → x ≤ xmax → |Φ r x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (𝒮 : Finset ℕ) (lam : ℕ → ℝ) (h𝒮 : ∀ p ∈ 𝒮, p.Prime)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ M → p ∈ 𝒮)
    (hlam : ∀ p ∈ 𝒮, Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 (lam p)))
    (hlamQ : ∀ p ∈ 𝒮, ∃ q : ℚ, lam p = q)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {L C Berr : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hB : 0 ≤ Berr)
    (X : ℕ → Finset ℕ) (cX : ℕ) (hXc : ∀ n, (X n).card ≤ cX) (hXS : ∀ n, ∀ p ∈ X n, p ∉ 𝒮)
    (hXexc : ∀ n p : ℕ, p.Prime → p ∈ X n → (p : ℝ) ≤ n * xmax →
      |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1)))
    (hbulk : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → p ∉ F → p ∉ X n → L * n < (p : ℝ) ^ 2 →
      (p : ℝ) ≤ n * xmax → |cp n p - n * Φ (p : ZMod M) ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p) ^ 2)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → (p ∈ F ∨ (p : ℝ) ^ 2 ≤ L * n) → (p : ℝ) ≤ n * xmax →
      |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    Tendsto (contentSum (1 / (xmax : ℝ)) cp) atTop
      (𝓝 ((M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (xmax : ℝ), Φ r x)) +
        ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ))) ∧
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (xmax : ℝ), Φ r x)) +
        ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ) ∈ closedForm := by
  classical
  have hxR : (0 : ℝ) < xmax := by exact_mod_cast hx
  have ha : (0 : ℝ) < 1 / (xmax : ℝ) := by positivity
  set cp' : ℕ → ℕ → ℝ := fun n p =>
    if p ∈ X n then (n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n) else cp n p with hcp'
  set C2 : ℝ := C₀ * (1 + Real.log (max (xmax : ℝ) 1) / Real.log 2) with hC2
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (hbd 1 isUnit_one (xmax : ℝ) hxR le_rfl)
  have hC2n : 0 ≤ C2 := by
    have : 0 ≤ Real.log (max (xmax : ℝ) 1) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (le_max_right _ _)) (Real.log_nonneg (by norm_num))
    positivity
  have hnl : ∀ n : ℕ, 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 1) := fun n => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    positivity
  have hΦX : ∀ n p : ℕ, 1 ≤ n → p.Prime → p ∉ 𝒮 → (p : ℝ) ≤ n * xmax →
      |(n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n)| * Real.log p ≤ C2 * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    intro n p hn hp hpS hpx
    have hcop : IsUnit (p : ZMod M) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => hpS (hdvd p hp hd))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hb := hbd _ hcop ((p : ℝ) / n) (by positivity) (by
      rw [div_le_iff₀ hn0]; linarith)
    have hlog := log_le_mul_log_succ hn (by exact_mod_cast hp.one_lt.le) hpx
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |Φ (p : ZMod M) ((p : ℝ) / n)| * Real.log p
        ≤ (n : ℝ) * C₀ * Real.log p := by gcongr
      _ ≤ (n : ℝ) * C₀ * ((1 + Real.log (max (xmax : ℝ) 1) / Real.log 2) * Real.log ((n : ℝ) + 1)) := by
          gcongr
      _ = C2 * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by rw [hC2]; ring
  have hn1 : ∀ n p : ℕ, p.Prime → (p : ℝ) ≤ n * xmax → 1 ≤ n := by
    intro n p hp hpa
    by_contra h0
    have : n = 0 := by omega
    subst this
    have h1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    simp at hpa
    exact hp.ne_zero hpa
  have hmain := ur_integration M hx hK1 hK cds tds hbd cp' 𝒮 lam h𝒮 hdvd
    (fun p hp => (hlam p hp).congr (fun n => by
      simp only [hcp']
      rw [if_neg (fun h => hXS n p h hp)]))
    hlamQ F hF hL (add_nonneg hC hC2n) hB
    (fun n p hp hpS hpF hps hpa => by
      by_cases hX : p ∈ X n
      · simp only [hcp', if_pos hX, sub_self, abs_zero]; positivity
      · simp only [hcp', if_neg hX]; exact hbulk n p hp hpS hpF hX hps hpa)
    (fun n p hp hpS hpFS hpa => by
      by_cases hX : p ∈ X n
      · simp only [hcp', if_pos hX]
        refine le_trans (hΦX n p (hn1 n p hp hpa) hp hpS hpa) ?_
        nlinarith [hnl n]
      · simp only [hcp', if_neg hX]
        have := hexc n p hp hpS hpFS hpa
        nlinarith [hnl n])
  obtain ⟨hlim, hmem⟩ := hmain
  refine ⟨?_, hmem⟩
  have hdiff : Tendsto (fun n : ℕ => contentSum (1 / (xmax : ℝ)) cp n - contentSum (1 / (xmax : ℝ)) cp' n)
      atTop (𝓝 0) := by
    have hbound := (tendsto_log_succ_div_nat.const_mul ((cX : ℝ) * (C + C2)))
    rw [mul_zero] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold contentSum
    rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    have hz : ∀ p ∈ primeWindow (1 / (xmax : ℝ)) n, p ∉ X n →
        cp n p * Real.log p - cp' n p * Real.log p = 0 := by
      intro p _ hX; simp only [hcp', if_neg hX]; ring
    have hsum : |∑ p ∈ primeWindow (1 / (xmax : ℝ)) n, (cp n p * Real.log p - cp' n p * Real.log p)| ≤
        (cX : ℝ) * (C + C2) * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∈ X n)]
      rw [Finset.sum_eq_zero (s := (primeWindow (1 / (xmax : ℝ)) n).filter (fun p => ¬ p ∈ X n))
        (fun p hp => hz p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2), add_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p ∈ (primeWindow (1 / (xmax : ℝ)) n).filter (fun p => p ∈ X n),
            |cp n p * Real.log p - cp' n p * Real.log p|
          ≤ ∑ p ∈ (primeWindow (1 / (xmax : ℝ)) n).filter (fun p => p ∈ X n),
              (C + C2) * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpw, hpX⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpp, hpa⟩ := (mem_primeWindow ha n p).mp hpw
            have hpa' : (p : ℝ) ≤ n * xmax := by
              rw [one_div, div_inv_eq_mul] at hpa; exact hpa
            have e1 := hXexc n p hpp hpX hpa'
            have e2 := hΦX n p hn hpp (hXS n p hpX) hpa'
            simp only [hcp', if_pos hpX]
            rw [← sub_mul, abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
            have e3 : |cp n p - (n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n)| * Real.log p ≤
                (|cp n p| + |(n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n)|) * Real.log p :=
              mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
            nlinarith
        _ ≤ (cX : ℝ) * ((C + C2) * ((n : ℝ) * Real.log ((n : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hc : ((((primeWindow (1 / (xmax : ℝ)) n).filter (fun p => p ∈ X n)).card : ℕ) : ℝ) ≤ cX := by
              have : ((primeWindow (1 / (xmax : ℝ)) n).filter (fun p => p ∈ X n)).card ≤ cX :=
                le_trans (Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)) (hXc n)
              exact_mod_cast this
            have h0 : 0 ≤ (C + C2) * ((n : ℝ) * Real.log ((n : ℝ) + 1)) :=
              mul_nonneg (add_nonneg hC hC2n) (hnl n)
            exact mul_le_mul_of_nonneg_right hc h0
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (cX : ℝ) * (C + C2) * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := hsum
      _ = (cX : ℝ) * (C + C2) * (Real.log ((n : ℝ) + 1) / n) * (n : ℝ) ^ 2 := by
          field_simp
  have := hlim.add hdiff
  rw [add_zero] at this
  exact this.congr (fun n => by ring)

/-- A linear-size score perturbation has zero limiting content if it is
sublinear on compact ratio windows outside a uniformly bounded count of primes. -/
theorem contentSum_tendsto_zero_of_compact_comparison_sparse {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (δ : ℕ → ℕ → ℝ)
    (hsize : ∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow a n, |δ n p| ≤ D * (n : ℝ))
    (hcompact : ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε →
      ∃ B : ℕ, ∃ S : ℕ → Finset ℕ, ∀ᶠ n : ℕ in atTop, (S n).card ≤ B ∧
        ∀ p ∈ primeWindow a n, (n : ℝ) * b ≤ p → p ∉ S n → |δ n p| ≤ ε * (n : ℝ)) :
    Tendsto (contentSum a δ) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L := Real.log 4
  have hL : 0 < L := Real.log_pos (by norm_num)
  let b := ε / (4 * (D + 1) * L)
  let η := ε * a / (4 * L)
  have hb : 0 < b := by dsimp [b]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have htail : D * (L * b) ≤ ε / 4 := by
    calc
      _ = (ε / 4) * (D / (D + 1)) := by
        dsimp only [b]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hhead : η * (L / a) = ε / 4 := by dsimp only [η]; field_simp
  obtain ⟨B, S, hS⟩ := hcompact b hb η hη
  let C := 1 + Real.log (max (1 / a) 1) / Real.log 2
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (max (1 / a) 1) := Real.log_nonneg (le_max_right _ _)
    dsimp only [C]
    positivity
  have hsmall := tendsto_log_succ_div_nat.const_mul (D * (B : ℝ) * C)
  rw [mul_zero] at hsmall
  have hsmall' := hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  have he : ∀ᶠ n : ℕ in atTop, dist (contentSum a δ n) 0 < ε := by
    filter_upwards [hsize, hS, eventually_ge_atTop 1, hsmall'] with n hn hcmp hn₁ heps
    obtain ⟨hcard, hcmp⟩ := hcmp
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn₁)
    let W := primeWindow a n
    let V := primeWindow (1 / b) n
    have hV (p : ℕ) : p ∈ V ↔ p.Prime ∧ (p : ℝ) ≤ (n : ℝ) * b := by
      simpa only [V, one_div, div_inv_eq_mul] using mem_primeWindow (one_div_pos.mpr hb) n p
    have hLW : (∑ p ∈ W, Real.log (p : ℝ)) ≤ L * ((n : ℝ) / a) := sum_log_window_le ha n
    have hLV : (∑ p ∈ W, if p ∈ V then Real.log (p : ℝ) else 0) ≤ L * ((n : ℝ) * b) := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
      simpa only [V, L, one_div, div_inv_eq_mul] using sum_log_window_le (one_div_pos.mpr hb) n
    have hLS : (∑ p ∈ W, if p ∈ S n then Real.log (p : ℝ) else 0) ≤
        (B : ℝ) * (C * Real.log ((n : ℝ) + 1)) := by
      rw [← Finset.sum_filter]
      calc
        _ ≤ ∑ _p ∈ W.filter (fun p => p ∈ S n), C * Real.log ((n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpp, hpw⟩ := (mem_primeWindow ha n p).mp (Finset.mem_filter.mp hp).1
          exact log_le_mul_log_succ hn₁ (by exact_mod_cast hpp.one_lt.le)
            (by simpa only [div_eq_mul_inv, one_div, one_mul] using hpw)
        _ = ((W.filter (fun p => p ∈ S n)).card : ℝ) * (C * Real.log ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          have hh : (W.filter (fun p => p ∈ S n)).card ≤ B :=
            (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2).trans hcard
          have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (mul_nonneg hC hlog)
    have ht (p : ℕ) (hp : p ∈ W) :
        |δ n p * Real.log (p : ℝ)| ≤ (n : ℝ) *
          (D * (if p ∈ V then Real.log (p : ℝ) else 0) +
            η * Real.log (p : ℝ) + D * (if p ∈ S n then Real.log (p : ℝ) else 0)) := by
      have hlog := Real.log_natCast_nonneg p
      have hmul := mul_le_mul_of_nonneg_right (hn p hp) hlog
      have hnd : 0 ≤ (n : ℝ) * D := mul_nonneg hn₀.le hD
      have hnη : 0 ≤ (n : ℝ) * η * Real.log p := mul_nonneg (mul_nonneg hn₀.le hη.le) hlog
      have hbad : 0 ≤ (n : ℝ) * D * (if p ∈ S n then Real.log (p : ℝ) else 0) := by
        apply mul_nonneg hnd
        split
        · exact hlog
        · exact le_rfl
      rw [abs_mul, abs_of_nonneg hlog]
      by_cases hpV : p ∈ V
      · rw [if_pos hpV]
        nlinarith only [hmul, hnη, hbad]
      · rw [if_neg hpV, mul_zero, zero_add]
        by_cases hs : p ∈ S n
        · rw [if_pos hs]
          nlinarith only [hmul, hnη]
        · rw [if_neg hs, mul_zero, add_zero]
          have hpp := ((mem_primeWindow ha n p).mp hp).1
          have hpb : (n : ℝ) * b ≤ p := le_of_lt (lt_of_not_ge fun h => hpV ((hV p).mpr ⟨hpp, h⟩))
          nlinarith only [mul_le_mul_of_nonneg_right (hcmp p hp hpb hs) hlog]
    have hsum : |∑ p ∈ W, δ n p * Real.log (p : ℝ)| ≤
        (ε / 2) * (n : ℝ) ^ 2 + (n : ℝ) * (D * (B : ℝ) * C * Real.log ((n : ℝ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        _ ≤ n * (D * (L * ((n : ℝ) * b)) + η * (L * ((n : ℝ) / a)) +
            D * ((B : ℝ) * (C * Real.log ((n : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLV hD)
            (mul_le_mul_of_nonneg_left hLW hη.le)) (mul_le_mul_of_nonneg_left hLS hD)) hn₀.le
        _ = (D * (L * b) + η * (L / a)) * (n : ℝ) ^ 2 +
            (n : ℝ) * (D * (B : ℝ) * C * Real.log ((n : ℝ) + 1)) := by ring
        _ ≤ _ := by
          have hsum₀ : D * (L * b) + η * (L / a) ≤ ε / 2 := by rw [hhead]; linarith only [htail]
          exact add_le_add (mul_le_mul_of_nonneg_right hsum₀ (sq_nonneg (n : ℝ))) le_rfl
    have hsmall : (n : ℝ) * (D * (B : ℝ) * C * Real.log ((n : ℝ) + 1)) <
        (ε / 2) * (n : ℝ) ^ 2 := by
      change D * (B : ℝ) * C * (Real.log ((n : ℝ) + 1) / n) < ε / 2 at heps
      rw [← mul_div_assoc, div_lt_iff₀ hn₀] at heps
      nlinarith only [mul_lt_mul_of_pos_left heps hn₀]
    rw [Real.dist_eq, sub_zero, contentSum, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
    apply (div_lt_iff₀ (sq_pos_of_pos hn₀)).mpr
    nlinarith only [hsum, hsmall]
  exact eventually_atTop.mp he

/-- A score perturbation with uniform linear size and sublinear size on
each positive ratio window has zero limiting content. -/
theorem contentSum_tendsto_zero_of_compact_comparison {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (δ : ℕ → ℕ → ℝ)
    (hsize : ∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow a n, |δ n p| ≤ D * (n : ℝ))
    (hcompact : ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow a n, (n : ℝ) * b ≤ p →
        |δ n p| ≤ ε * (n : ℝ)) :
    Tendsto (contentSum a δ) atTop (𝓝 0) := by
  apply contentSum_tendsto_zero_of_compact_comparison_sparse ha hD δ hsize
  intro b hb ε hε
  exact ⟨0, fun _ => ∅, (hcompact b hb ε hε).mono fun _ hn =>
    ⟨le_rfl, fun p hp hp' _ => hn p hp hp'⟩⟩

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.ur_integration_X
