module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWild
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWildSelector

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
  CatalanMeasure.GenD.TwoAdic OAI.InternalCatalan

theorem betaParametersAt_degreeGuard (S : BetaScheme) (N : ℕ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) (hNpos : 0 < N) (hg : 2*S.g < S.n) :
    2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1 := by
  obtain ⟨hn, _, _, hg', _⟩ := betaParametersAt_exact S N hS hN
  have hNq : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hm := mul_lt_mul_of_pos_right hg hNq
  have h : 2 * ((betaParametersAt S N).g0 : ℚ) < ((betaParametersAt S N).n0 : ℚ) := by
    rw [hg', hn, ← mul_assoc]
    exact hm
  simp only [Parameters.n, Parameters.g, Nat.mul_one]
  exact_mod_cast h

/-- Quantitative raw Chebyshev bound at prime 2, including zero
shift, filter order and common factor. -/
theorem betaRawWild_bound (S : BetaScheme) (N : ℕ) (z : ℚ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) (hNpos : 0 < N) (hg : 2*S.g < S.n)
    (hd : (betaRawMatrix S N z).det ≠ 0) :
    let P := betaParametersAt S N;
    -((betaRawWildCost S : ℝ) * (N : ℝ)^2 + (3/2 : ℝ) * (P.n 1 : ℝ)) -
      (P.n 1 : ℝ) * Real.logb 2 (8 * discrepancyNormFactor z * (P.H 1 : ℝ)^2) ≤
        (padicValRat 2 (betaRawMatrix S N z).det : ℝ) := by
  let P := betaParametersAt S N
  have hg' := betaParametersAt_degreeGuard S N hS hN hNpos hg
  have hH : 0 < P.H 1 := by
    change 2*P.g 1 < P.n 1 at hg'
    unfold Parameters.H Parameters.C Parameters.L
    omega
  have hdet : CatalanMeasure.Parametric.determinantRat P z 1 = (betaRawMatrix S N z).det := rfl
  have hw := betaDeterminant_twoAdic_valuation_lower P z hg' hH (by simpa only [hdet] using hd)
  rw [betaRawWildCost_at S N hS hN, hdet] at hw
  exact hw

end CatalanCore.Uniform.Content.Generic.UR
