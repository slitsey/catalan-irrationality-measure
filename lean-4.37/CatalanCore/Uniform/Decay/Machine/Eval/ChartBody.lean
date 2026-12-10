module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartBranch

@[expose] public section

/-!# DF05 pw-assemble: Taylor coefficients of the chart integrand's body

`IsTaylor` of `P(τ, w(τ))` for a polynomial family `P`, and of a quotient `N/D` (formal division by a
series with nonzero constant term).
-/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology
open Eval (IsTaylor evalSeries)

theorem IsTaylor.of_at {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (h : HasFPowerSeriesAt f p 0) :
    IsTaylor f fun n => p.coeff n := by
  intro m
  have := h.isBigO_sub_partialSum_pow m
  refine this.congr_left fun τ => ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isTaylor_eval {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) {w : ℂ → ℂ} {b : ℕ → ℂ} (hb : IsTaylor w b) :
    IsTaylor (fun τ => P.eval x τ (w τ)) fun j => PowerSeries.coeff j
      (evalSeries (fun k => ((CFP.toPolynomial (P.coeffAt k) x : Polynomial ℂ) : PowerSeries ℂ)) P.deg
        (PowerSeries.mk b)) := by
  set Pk : ℕ → Polynomial ℂ := fun k => CFP.toPolynomial (P.coeffAt k) x with hP
  have hbs : IsTaylor w fun j => PowerSeries.coeff j (PowerSeries.mk b) := by
    simpa [PowerSeries.coeff_mk] using hb
  have := Eval.IsTaylor.sum (Finset.range (P.deg + 1))
    (f := fun k τ => (Pk k).eval τ * w τ ^ k)
    (c := fun k j => PowerSeries.coeff j (((Pk k : Polynomial ℂ) : PowerSeries ℂ) * (PowerSeries.mk b) ^ k))
    (fun k _ => (Eval.isTaylor_polySeries (Pk k)).mul (hbs.pow k))
  have hc : (fun j => ∑ k ∈ Finset.range (P.deg + 1),
      PowerSeries.coeff j (((Pk k : Polynomial ℂ) : PowerSeries ℂ) * (PowerSeries.mk b) ^ k)) =
      fun j => PowerSeries.coeff j (evalSeries (fun k => ((Pk k : Polynomial ℂ) : PowerSeries ℂ)) P.deg
        (PowerSeries.mk b)) := by
    funext j
    simp only [evalSeries, map_sum]
  rw [hc] at this
  refine this.congr (Filter.Eventually.of_forall fun τ => ?_)
  rw [P.eval_eq_range x τ (w τ)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  simp only [hP, toPolynomial_eval, CurvePoly.cval, CurvePoly.coeffAt, dif_pos hk']

theorem isTaylor_div {N D : ℂ → ℂ} {ν δ : PowerSeries ℂ} (hN : IsTaylor N fun n => PowerSeries.coeff n ν)
    (hD : IsTaylor D fun n => PowerSeries.coeff n δ) (hDc : ContinuousAt D 0) (hD0 : D 0 ≠ 0)
    (hNd : ∀ᶠ τ in 𝓝 (0 : ℂ), DifferentiableAt ℂ N τ) (hDd : ∀ᶠ τ in 𝓝 (0 : ℂ), DifferentiableAt ℂ D τ) :
    IsTaylor (fun τ => N τ / D τ) fun n => PowerSeries.coeff n (ν * δ⁻¹) := by
  have hDne : ∀ᶠ τ in 𝓝 (0 : ℂ), D τ ≠ 0 := hDc.eventually_ne hD0
  have hG : ∀ᶠ τ in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun τ => N τ / D τ) τ := by
    filter_upwards [hNd, hDd, hDne] with τ h1 h2 h3 using h1.div h2 h3
  have hGa : AnalyticAt ℂ (fun τ => N τ / D τ) 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr hG
  have hGt := IsTaylor.of_at hGa.hasFPowerSeriesAt
  set γ : PowerSeries ℂ := PowerSeries.mk fun n => (FormalMultilinearSeries.ofScalars ℂ
    fun n => iteratedDeriv n (fun τ => N τ / D τ) 0 / n.factorial).coeff n with hγ
  have hGt' : IsTaylor (fun τ => N τ / D τ) fun n => PowerSeries.coeff n γ := by
    simpa [hγ, PowerSeries.coeff_mk] using hGt
  have hmul : γ * δ = ν := by
    refine Eval.IsTaylor.mul_eq hD hGt' hN ?_
    filter_upwards [hDne] with τ h3
    exact div_mul_cancel₀ _ h3
  have hδ0 : PowerSeries.constantCoeff δ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, IsTaylor.zero_coeff hD hDc]; exact hD0
  have : γ = ν * δ⁻¹ := by
    rw [← hmul, mul_assoc, PowerSeries.mul_inv_cancel δ hδ0, mul_one]
  rw [this] at hGt'
  exact hGt'

end CatalanCore.Uniform.Decay.Machine
