module

public import CatalanCore.Uniform.Content.Generic.HOL.BetaScheme
public import CatalanMeasure.Parametric.Polynomial

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

/-- The half-coset pairing and its matched companion. -/
def betaMatched (S : BetaScheme) : Prop :=
  S.beta = 1 / 2 ∧ S.cP = 2 ∧ S.cD = -3 / 2

instance (S : BetaScheme) : Decidable (betaMatched S) := by
  unfold betaMatched
  infer_instance

/-- The original construction uses an integral dilation of the
rational descriptor. -/
def betaIntegralDilation (S : BetaScheme) (N : ℕ) : Prop :=
  (S.n * N).den = 1 ∧ (S.b * N).den = 1 ∧ (S.q * N).den = 1 ∧
    (S.g * N).den = 1 ∧ (S.h * N).den = 1

instance (S : BetaScheme) (N : ℕ) : Decidable (betaIntegralDilation S N) := by
  unfold betaIntegralDilation
  infer_instance

/-- `hol_pairing_pade.py:per_prime`, (B7). All nine point orders
are integral at the physical scale. -/
def _root_.CatalanCore.Uniform.Content.Generic.HOL.BetaScheme.ScaleOK
    (S : BetaScheme) (N : ℕ) : Prop :=
  (S.n * N).den = 1 ∧ (S.b * N).den = 1 ∧ (S.q * N).den = 1 ∧
  (S.g * N).den = 1 ∧ (S.h * N).den = 1 ∧ (S.L * N).den = 1 ∧
  (S.C * N).den = 1 ∧ (S.Hdeg * N).den = 1 ∧ (S.A * N).den = 1

instance (S : BetaScheme) (N : ℕ) : Decidable (S.ScaleOK N) := by
  unfold BetaScheme.ScaleOK
  infer_instance

theorem betaScaleOK_iff (S : BetaScheme) (N : ℕ) :
    S.ScaleOK N ↔ betaIntegralDilation S N := by
  constructor
  · rintro ⟨hn,hb,hq,hg,hh,_,_,_,_⟩
    exact ⟨hn,hb,hq,hg,hh⟩
  · rintro ⟨hn,hb,hq,hg,hh⟩
    have hadd {a b : ℚ} (ha : a.den = 1) (hb : b.den = 1) : (a+b).den = 1 := by
      rw [← Rat.intCast_num_of_den_eq_one ha,← Rat.intCast_num_of_den_eq_one hb,← Int.cast_add]
      exact Rat.den_intCast _
    have hL : (S.L*N).den = 1 := by
      rw [BetaScheme.L,add_mul,add_mul]
      exact hadd (hadd hn hb) hq
    have hC : (S.C*N).den = 1 := by
      rw [BetaScheme.C,add_mul]
      exact hadd hL hg
    have hH : (S.Hdeg*N).den = 1 := by
      rw [BetaScheme.Hdeg,add_mul]
      exact hadd hC hh
    have hA : (S.A*N).den = 1 := by
      rw [BetaScheme.A,add_mul,add_mul,mul_assoc,two_mul]
      exact hadd (hadd hb hq) (hadd hg hg)
    exact ⟨hn,hb,hq,hg,hh,hL,hC,hH,hA⟩

/-- Integral row and column orders at the selected scale. -/
def betaParametersAt (S : BetaScheme) (N : ℕ) : Parameters :=
  ⟨⌊S.n * N⌋₊, ⌊S.b * N⌋₊, ⌊S.q * N⌋₊, ⌊S.g * N⌋₊, ⌊S.h * N⌋₊⟩

private theorem beta_floor_cast (x : ℚ) (hx : 0 ≤ x) (hd : x.den = 1) :
    (⌊x⌋₊ : ℚ) = x := by
  have hn : 0 ≤ x.num := by
    rw [← Rat.intCast_num_of_den_eq_one hd] at hx
    exact_mod_cast hx
  have he : (x.num.toNat : ℚ) = x := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.intCast_num_of_den_eq_one hd]
  rw [← he, Nat.floor_natCast]

theorem betaParametersAt_exact (S : BetaScheme) (N : ℕ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) :
    let P := betaParametersAt S N
    (P.n0 : ℚ) = S.n * N ∧ (P.b0 : ℚ) = S.b * N ∧ (P.q0 : ℚ) = S.q * N ∧
      (P.g0 : ℚ) = S.g * N ∧ (P.h0 : ℚ) = S.h * N := by
  obtain ⟨hn, hb, hq, hg, hh, _, _⟩ := hS
  obtain ⟨hn', hb', hq', hg', hh'⟩ := hN
  have hz : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  exact ⟨beta_floor_cast _ (mul_nonneg hn hz) hn', beta_floor_cast _ (mul_nonneg hb hz) hb',
    beta_floor_cast _ (mul_nonneg hq hz) hq', beta_floor_cast _ (mul_nonneg hg hz) hg',
    beta_floor_cast _ (mul_nonneg hh hz) hh'⟩

theorem betaParametersAt_H (S : BetaScheme) (N : ℕ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) :
    ((betaParametersAt S N).H 1 : ℚ) = S.Hdeg * N := by
  obtain ⟨hn, hb, hq, hg, hh⟩ := betaParametersAt_exact S N hS hN
  simp only [Parameters.H, Parameters.C, Parameters.L, Parameters.n, Parameters.b, Parameters.q,
    Parameters.g, Parameters.h, Nat.mul_one, Nat.cast_add, hn, hb, hq, hg, hh,
    BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L, add_mul]

/-- The specialization of the actual raw Chebyshev pencil at an
integral dilation. -/
noncomputable def betaRawMatrix (S : BetaScheme) (N : ℕ) (z : ℚ) :
    Matrix (Fin ((betaParametersAt S N).n 1)) (Fin ((betaParametersAt S N).n 1)) ℚ :=
  Matrix.of fun r k => filteredEntryRat (betaParametersAt S N) z 1 r.val k.val

theorem betaRawMatrix_det (S : BetaScheme) (N : ℕ) (z : ℚ) :
    (betaRawMatrix S N z).det = (deltaPoly (betaParametersAt S N) 1).eval z :=
  (eval_deltaPoly _ _ _).symm

/-- Read the matched raw representative from point data at integral dilations. -/
noncomputable def betaMatrixAt (P : PointForm) (N : ℕ) (z : ℚ) :
    Option (Σ n : ℕ, Matrix (Fin n) (Fin n) ℚ) :=
  P.betaScheme?.bind fun S =>
    if S.Covers ∧ betaMatched S ∧ betaIntegralDilation S N
    then some ⟨_, betaRawMatrix S N z⟩ else none

theorem betaMatrixAt_compile (S : BetaScheme) (N : ℕ) (z : ℚ)
    (hS : S.Covers) (hM : betaMatched S)
    (hN : betaIntegralDilation S N) :
    betaMatrixAt S.compile N z = some ⟨_, betaRawMatrix S N z⟩ := by
  simp [betaMatrixAt, S.compile_betaScheme, hS, hM, hN]

end CatalanCore.Uniform.Content.Generic.UR
