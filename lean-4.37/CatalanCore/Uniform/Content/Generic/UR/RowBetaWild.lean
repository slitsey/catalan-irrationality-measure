module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDescriptor
public import CatalanMeasure.GenD.TwoAdic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric CatalanMeasure.GenD.TwoAdic
  OAI.InternalCatalan

/-- The raw Chebyshev cost at 2, per square of the dilation scale. -/
def betaRawWildCost (S : BetaScheme) : ℚ := (S.n + S.Hdeg - S.b) ^ 2 / 8 - S.n ^ 2 / 2

theorem betaRawWildCost_at (S : BetaScheme) (N : ℕ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) :
    let P := betaParametersAt S N
    A2 (P.n 1 : ℝ) (P.H 1 : ℝ) (P.b 1 : ℝ) = (betaRawWildCost S : ℝ) * (N : ℝ)^2 := by
  obtain ⟨hn, hb, _, _, _⟩ := betaParametersAt_exact S N hS hN
  have hn' : ((betaParametersAt S N).n 1 : ℝ) = (S.n : ℝ) * N := by
    exact_mod_cast (show ((betaParametersAt S N).n 1 : ℚ) = S.n * N by simpa [Parameters.n] using hn)
  have hb' : ((betaParametersAt S N).b 1 : ℝ) = (S.b : ℝ) * N := by
    exact_mod_cast (show ((betaParametersAt S N).b 1 : ℚ) = S.b * N by simpa [Parameters.b] using hb)
  have hH' : ((betaParametersAt S N).H 1 : ℝ) = (S.Hdeg : ℝ) * N := by
    exact_mod_cast betaParametersAt_H S N hS hN
  dsimp only
  rw [hn', hb', hH', A2_scale]
  congr 1
  simp [betaRawWildCost, A2]

theorem betaParametersAt_admissible (S : BetaScheme) (N : ℕ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) (hN₀ : 0 < N)
    (hb : 0 < S.b) (hq : 0 < S.q) (hh : 0 < S.h) (hg : 2 * S.g < S.n) :
    Admissible (betaParametersAt S N) := by
  obtain ⟨hn', hb', hq', hg', hh'⟩ := betaParametersAt_exact S N hS hN
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN₀
  have hn : 0 < S.n := by linarith only [hg, hS.2.2.2.1]
  have hgs := mul_lt_mul_of_pos_right hg hNq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (hn'.symm ▸ mul_pos hn hNq)
  · exact_mod_cast (hb'.symm ▸ mul_pos hb hNq)
  · exact_mod_cast (hq'.symm ▸ mul_pos hq hNq)
  · exact_mod_cast (hh'.symm ▸ mul_pos hh hNq)
  · have h : 2 * ((betaParametersAt S N).g0 : ℚ) < ((betaParametersAt S N).n0 : ℚ) := by
      rw [hg', hn', ← mul_assoc]
      exact hgs
    exact_mod_cast h

/-- Quantitative raw-prime bound at integral dilates where the
existing Chebyshev contact theorem applies. -/
theorem betaRawWild_admissible (S : BetaScheme) (N : ℕ) (z : ℚ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) (hP : Admissible (betaParametersAt S N))
    (hd : (betaRawMatrix S N z).det ≠ 0) :
    let P := betaParametersAt S N;
    -((betaRawWildCost S : ℝ) * (N : ℝ)^2 + (3/2 : ℝ) * (P.n 1 : ℝ)) -
      (P.n 1 : ℝ) * Real.logb 2 (8 * discrepancyNormFactor z * (P.H 1 : ℝ)^2) ≤
          (padicValRat 2 (betaRawMatrix S N z).det : ℝ) := by
  let P := betaParametersAt S N
  have hH : 0 < P.H 1 := by
    have hn : 0 < P.n 1 := n_pos hP (show (1 : ℕ) > 0 by decide)
    simp only [Parameters.H, Parameters.C, Parameters.L]
    omega
  have hdet : determinantRat P z 1 = (betaRawMatrix S N z).det := rfl
  have hw := determinantRat_two_adic_valuation_lower P hP z (by decide) hH (by simpa only [hdet] using hd)
  rw [betaRawWildCost_at S N hS hN, hdet] at hw
  exact hw

end CatalanCore.Uniform.Content.Generic.UR
