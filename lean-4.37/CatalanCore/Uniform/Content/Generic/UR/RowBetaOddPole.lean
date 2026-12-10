module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddLower
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddUpper
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFinite
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPole

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset OAI.InternalCatalan CatalanMeasure.Parametric
  CatalanCore.Uniform.Content.Generic.HOL

def betaFinitePoleLoss (P : Parameters) (p : ℕ) : ℕ :=
  if 2*p ≤ P.H 1 then lowerPrimeLoss P 1 p else upperPrimeLoss P 1 p

theorem betaUpperLoss_trivial (P : Parameters) (p : ℕ)
    (hH : P.H 1 < 2*p) (hb : p ≤ P.b 1 ∨ P.L 1 < P.H 1-p) :
    upperPrimeLoss P 1 p = 2*P.n 1 := by
  have hLH : P.L 1 ≤ P.H 1 := by unfold Parameters.H Parameters.C; omega
  have ha : min (P.A 1) (P.L 1-p) ≤ P.b 1 := by
    rcases hb with hb|hL
    · have := min_le_right (P.A 1) (P.L 1-p)
      omega
    · have : P.L 1 ≤ p := by omega
      simp [Nat.sub_eq_zero_of_le this]
  have hc : min p (P.L 1) ≤ max (P.b 1) (P.H 1-p) := by
    rcases hb with hb|hL
    · exact (min_le_left _ _).trans (hb.trans (le_max_left _ _))
    · exact (min_le_right _ _).trans (hL.le.trans (le_max_right _ _))
  have hR : paramUpperRetainedSize P p 1 = P.n 1+P.q 1 := by
    simp only [paramUpperRetainedSize,Fintype.card_coe,paramUpperRetainedSet_card,
      Nat.sub_eq_zero_of_le ha,Nat.sub_eq_zero_of_le hc,Nat.sub_zero]
    unfold Parameters.L
    omega
  unfold upperPrimeLoss
  rw [hR, min_eq_left (by omega)]

/-- The B11 finite pole count holds without extra side conditions on
the design. A missing upper column range gives the basic two-rung
bound; the other upper cases use paired and sheared columns. -/
theorem betaRawMatrix_finitePole (S : BetaScheme) (N : ℕ) (z : ℚ) {p : ℕ} [Fact p.Prime]
    (hp₂ : p ≠ 2) (hH : (betaParametersAt S N).H 1 < p^2) (hpH : p ≤ (betaParametersAt S N).H 1)
    (hg : 2*(betaParametersAt S N).g 1 < (betaParametersAt S N).n 1)
    (hz : (z.den : ZMod p) ≠ 0) :
    -(betaFinitePoleLoss (betaParametersAt S N) p : ℤ) ≤
      padicValRat p (betaRawMatrix S N z).det := by
  let P := betaParametersAt S N
  have hdet : CatalanMeasure.Parametric.determinantRat P z 1 = (betaRawMatrix S N z).det := rfl
  have basic :
      -(2*P.n 1 : ℤ) ≤ padicValRat p (betaRawMatrix S N z).det := by
    have hb := residue_rank_valuation_lower (p := p) (betaRawMatrix S N z)
      (betaRawMatrix_scaled_den S N z hp₂ hH hz) (e := 0) (by omega)
      (by rw [Nat.sub_zero]; exact Matrix.rank_le_width _)
    simpa only [Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat] using hb
  unfold betaFinitePoleLoss
  by_cases hlow : 2*p ≤ P.H 1
  · rw [if_pos hlow,← hdet]
    exact betaDeterminant_lowerPrime_valuation hp₂ hg hH z
      (rational_residue_mul (a := (p : ℚ)) (by simp) hz).1
  · rw [if_neg hlow]
    by_cases hub : P.b 1 < p ∧ P.H 1-p ≤ P.L 1
    · rw [← hdet]
      exact betaDeterminant_upperPrime_valuation P hg hp₂ (by decide) hH hpH (by omega) hub.1 hub.2 z hz
    · rw [betaUpperLoss_trivial P p (by omega) (by omega), Nat.cast_mul, Nat.cast_ofNat]
      exact basic

end CatalanCore.Uniform.Content.Generic.UR
