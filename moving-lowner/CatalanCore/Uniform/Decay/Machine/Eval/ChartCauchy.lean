module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTaylor

@[expose] public section

/-!# DF05 pw-assemble: Cauchy estimate and remainder for a function analytic on a disc

For `g` continuous on `|τ| ≤ R`, complex differentiable on `|τ| < R` and bounded by `M` on `|τ| = R`: the
Taylor coefficients `b_n` of `g` at `0` satisfy `|b_n| ≤ M / R^n`, and for `|τ| ≤ R/2` the truncation error
is at most `2 M (|τ|/R)^K`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology Asymptotics Finset

theorem IsTaylor.of_ball {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall g p 0 r) : IsTaylor g fun n => p.coeff n := by
  intro m
  have := h.hasFPowerSeriesAt.isBigO_sub_partialSum_pow m
  refine this.congr_left fun τ => ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cauchy_taylor {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    (hc : ContinuousOn g (Metric.closedBall 0 R)) (hd : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hM : ∀ τ : ℂ, ‖τ‖ = R → ‖g τ‖ ≤ M) :
    ∃ b : ℕ → ℂ, IsTaylor g b ∧ (∀ n, ‖b n‖ ≤ M * (R ^ n)⁻¹) ∧
      ∀ τ : ℂ, ‖τ‖ ≤ R / 2 → ∀ K : ℕ, ‖g τ - ∑ i ∈ range K, b i * τ ^ i‖ ≤ 2 * M * (‖τ‖ / R) ^ K := by
  set R' : NNReal := ⟨R, hR.le⟩ with hR'
  have hR'c : (R' : ℝ) = R := rfl
  have hball : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R) 0 (R' : ENNReal) := by
    have := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (R := R') (c := 0) (f := g)
      (s := ∅) Set.countable_empty (by simpa [hR'c] using hc)
      (fun z hz => (hd z (by simpa [hR'c] using hz.1)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by simpa [hR'c] using hz.1)))
      (by exact_mod_cast hR)
    simpa [hR'c] using this
  set p := cauchyPowerSeries g 0 R with hp
  have hcoef : ∀ n, ‖p.coeff n‖ ≤ M * (R ^ n)⁻¹ := by
    intro n
    rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le g 0 R n).trans ?_
    have hint : IntervalIntegrable (fun θ : ℝ => ‖g (circleMap 0 R θ)‖) MeasureTheory.volume 0 (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (hc.comp (continuous_circleMap 0 R).continuousOn (fun θ _ => ?_)).norm
      simp [abs_of_pos hR]
    have hI : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, M :=
      intervalIntegral.integral_mono_on (by positivity) hint intervalIntegrable_const
        (fun θ _ => hM _ (by simp [abs_of_pos hR]))
    rw [intervalIntegral.integral_const] at hI
    have h2 : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖) ≤ M := by
      have hpi : 0 < 2 * Real.pi := by positivity
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi - 0) • M) :=
            mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hpi.le)
        _ = M := by simp [smul_eq_mul]; field_simp
    rw [abs_of_pos hR, inv_pow]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine ⟨fun n => p.coeff n, IsTaylor.of_ball hball, hcoef, ?_⟩
  intro τ hτ K
  have hτR : ‖τ‖ < R := by
    have : 0 ≤ ‖τ‖ := norm_nonneg τ
    by_contra h
    push_neg at h
    nlinarith
  have hmem : τ ∈ Metric.eball (0 : ℂ) (R' : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right]
    exact_mod_cast (show ‖τ‖₊ < R' from by
      rw [← NNReal.coe_lt_coe]; simpa [hR'c] using hτR)
  have hsum := hball.hasSum (y := τ) hmem
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at hsum
  have hsum' : HasSum (fun n => p.coeff n * τ ^ n) (g τ) := by
    simpa [mul_comm] using hsum
  have htail := (hasSum_nat_add_iff' K).mpr hsum'
  set r : ℝ := ‖τ‖ / R with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hR]; linarith
  have hgeo : HasSum (fun n : ℕ => M * r ^ K * r ^ n) (M * r ^ K * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left (M * r ^ K)
  have hb : ∀ n : ℕ, ‖p.coeff (n + K) * τ ^ (n + K)‖ ≤ M * r ^ K * r ^ n := by
    intro n
    rw [norm_mul, norm_pow]
    calc ‖p.coeff (n + K)‖ * ‖τ‖ ^ (n + K) ≤ M * (R ^ (n + K))⁻¹ * ‖τ‖ ^ (n + K) :=
          mul_le_mul_of_nonneg_right (hcoef _) (by positivity)
      _ = M * r ^ K * r ^ n := by
          rw [mul_assoc (M) (r ^ K), ← pow_add, add_comm K n, hr, div_eq_mul_inv, mul_pow, inv_pow]
          ring
  have h1 := htail.norm_le_of_bounded hgeo hb
  have h2 : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  calc ‖g τ - ∑ i ∈ range K, p.coeff i * τ ^ i‖ ≤ M * r ^ K * (1 - r)⁻¹ := h1
    _ ≤ M * r ^ K * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * M * (‖τ‖ / R) ^ K := by rw [hr]; ring

/-- A quotient of analytic functions: if `G * D = N` near `0`, the formal series satisfy `γ δ = ν`. -/
theorem IsTaylor.mul_eq {N D G : ℂ → ℂ} {ν δ γ : PowerSeries ℂ}
    (hD : IsTaylor D fun n => PowerSeries.coeff n δ) (hG : IsTaylor G fun n => PowerSeries.coeff n γ)
    (hN : IsTaylor N fun n => PowerSeries.coeff n ν) (h : ∀ᶠ τ in 𝓝 (0 : ℂ), G τ * D τ = N τ) :
    γ * δ = ν := by
  have h1 := (hG.mul hD).congr h
  have h2 := IsTaylor.unique h1 hN
  ext n
  exact congrFun h2 n

end CatalanCore.Uniform.Decay.Machine.Eval
