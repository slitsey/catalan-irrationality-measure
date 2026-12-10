module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildRead

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
  CatalanMeasure.GenD.TwoAdic OAI.InternalCatalan Filter
open scoped Topology

theorem betaWildLog_linear (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (3/2 + Real.logb 2 (c*(N : ℝ)^2))/(N : ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)/(N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) (1 : ℝ) 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hs := (hi.const_mul (3/2 + Real.logb 2 c)).add (hl.const_mul 2)
  simp only [mul_zero,add_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Real.logb_mul hc.ne' (pow_ne_zero _ hNr),Real.logb_pow]
  push_cast
  ring

/-- The raw wild-prime error is subquadratic in the physical
scale on the entire integral dilation progression. -/
theorem betaRawWild_eventually (S : BetaScheme) (z : ℚ) (hS : S.Covers) (hg : 2*S.g < S.n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, betaIntegralDilation S N → (betaRawMatrix S N z).det ≠ 0 →
      -(betaRawWildCost S : ℝ)-ε ≤ (padicValRat 2 (betaRawMatrix S N z).det : ℝ)/(N : ℝ)^2 := by
  have hnq : 0 < S.n := by linarith [hS.2.2.2.1]
  have hHq : 0 < S.Hdeg := by
    unfold BetaScheme.Hdeg BetaScheme.C BetaScheme.L
    linarith [hS.2.1,hS.2.2.1,hS.2.2.2.1,hS.2.2.2.2.1]
  let c := 8 * discrepancyNormFactor z * (S.Hdeg : ℝ)^2
  have hc : 0 < c := by
    dsimp [c]
    have hF : 0 < discrepancyNormFactor z := (show (0:ℝ)<1 by norm_num).trans_le (one_le_discrepancyNormFactor z)
    have hH : (0 : ℝ) < S.Hdeg := by exact_mod_cast hHq
    positivity
  have ht := (betaWildLog_linear c hc).const_mul (S.n : ℝ)
  simp only [mul_zero] at ht
  filter_upwards [(tendsto_order.mp ht).2 ε hε,eventually_gt_atTop (0 : ℕ)] with N he hN hi hd
  let P := betaParametersAt S N
  obtain ⟨hₙ,_,_,_,_⟩ := betaParametersAt_exact S N hS hi
  have hₕ := betaParametersAt_H S N hS hi
  have hn : (P.n 1 : ℝ) = (S.n : ℝ)*(N : ℝ) := by
    have h : (P.n 1 : ℚ) = S.n*N := by simpa [P,Parameters.n] using hₙ
    exact_mod_cast h
  have hH : (P.H 1 : ℝ) = (S.Hdeg : ℝ)*(N : ℝ) := by exact_mod_cast hₕ
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hmul : 8 * discrepancyNormFactor z * (P.H 1 : ℝ)^2 = c*(N : ℝ)^2 := by
    rw [hH]
    unfold c
    ring
  have hw := betaRawWild_bound S N z hS hi hN hg hd
  change -((betaRawWildCost S : ℝ) * (N : ℝ)^2 + (3/2 : ℝ)*(P.n 1 : ℝ)) -
    (P.n 1 : ℝ) * Real.logb 2 (8*discrepancyNormFactor z*(P.H 1 : ℝ)^2) ≤ _ at hw
  rw [hn,hmul] at hw
  change (S.n : ℝ) * ((3/2+Real.logb 2 (c*(N : ℝ)^2))/(N : ℝ)) < ε at he
  rw [← mul_div_assoc] at he
  have herr := (div_lt_iff₀ hN₀).mp he
  have herr' := mul_le_mul_of_nonneg_right herr.le hN₀.le
  apply (le_div_iff₀ (sq_pos_of_pos hN₀)).mpr
  nlinarith only [hw,herr']

end CatalanCore.Uniform.Content.Generic.UR
