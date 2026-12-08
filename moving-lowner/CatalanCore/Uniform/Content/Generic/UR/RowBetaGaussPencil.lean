module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDescriptor
public import CatalanCore.Uniform.Content.Generic.UR.GaussField

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric Matrix Polynomial GaussField

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def betaGaussX : GaussK p Unit :=
  algebraMap (MvPolynomial Unit ℚ_[p]) (GaussK p Unit) (MvPolynomial.X ())

def betaGaussRat : ℚ →+* GaussK p Unit :=
  (algebraMap ℚ_[p] (GaussK p Unit)).comp (algebraMap ℚ ℚ_[p])

theorem betaGaussRat_valuation (a : ℚ) (ha : a ≠ 0) :
    gaussVal p Unit (betaGaussRat p a) = (padicValRat p a : WithTop ℤ) := by
  change gaussVal p Unit (algebraMap ℚ_[p] (GaussK p Unit) (a : ℚ_[p])) = _
  rw [gaussVal_algebraMap,Padic.addValuation.apply (by exact_mod_cast ha),Padic.valuation_ratCast]

theorem betaGaussX_nonneg : 0 ≤ gaussVal p Unit (betaGaussX p) := by
  classical
  change 0 ≤ gaussVal p Unit (algebraMap (MvPolynomial Unit ℚ_[p]) (GaussK p Unit) (MvPolynomial.X ()))
  rw [show gaussVal p Unit (algebraMap (MvPolynomial Unit ℚ_[p]) (GaussK p Unit) (MvPolynomial.X ())) =
      gv (MvPolynomial.X () : MvPolynomial Unit ℚ_[p]) from
    Valuation.extendToLocalization_apply_map_apply (gaussValA p Unit)
      (gaussValA_supp p Unit) (GaussK p Unit) (MvPolynomial.X ())]
  rw [le_gv_iff]
  intro m
  rw [MvPolynomial.coeff_X]
  split <;> simp

/-- The actual raw matrix pencil in the free Catalan companion. -/
def betaRawGaussMatrix (S : BetaScheme) (N : ℕ) :
    Matrix (Fin ((betaParametersAt S N).n 1)) (Fin ((betaParametersAt S N).n 1)) (GaussK p Unit) :=
  let P := betaParametersAt S N
  betaGaussX p • (measureCatalanMatrix P 1).map (betaGaussRat p) +
    (measureBaseMatrix P 1).map (betaGaussRat p)

theorem betaRawGaussMatrix_det (S : BetaScheme) (N : ℕ) :
    (betaRawGaussMatrix p S N).det =
      eval₂ (betaGaussRat p) (betaGaussX p) (deltaPoly (betaParametersAt S N) 1) := by
  let P := betaParametersAt S N
  let F := eval₂RingHom (betaGaussRat p) (betaGaussX p)
  change _ = F (deltaPoly P 1)
  unfold deltaPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [betaRawGaussMatrix,F,P,measureBaseMatrix,measureCatalanMatrix]
  exact mul_comm _ _

structure BetaCompiledPencil (p : ℕ) [Fact p.Prime] where
  size : ℕ
  matrix : Matrix (Fin size) (Fin size) (GaussK p Unit)

def BetaCompiledPencil.det {p : ℕ} [Fact p.Prime] (M : BetaCompiledPencil p) : GaussK p Unit :=
  M.matrix.det

/-- The formal raw representative compiled from the matched Padé
point form at a HOL (B7) integral scale. -/
def betaCompiledAt {p : ℕ} [Fact p.Prime] (P : PointForm) (N : ℕ) :
    Option (BetaCompiledPencil p) :=
  P.betaScheme?.bind fun S =>
    if S.Covers ∧ betaMatched S ∧ S.ScaleOK N then
      some ⟨_, betaRawGaussMatrix p S N⟩ else none

theorem betaCompiledAt_compile (S : BetaScheme) (N : ℕ)
    (hS : S.Covers) (hM : betaMatched S) (hN : S.ScaleOK N) :
    betaCompiledAt (p := p) S.compile N = some ⟨_, betaRawGaussMatrix p S N⟩ := by
  simp [betaCompiledAt,S.compile_betaScheme,hS,hM,hN]

end

end CatalanCore.Uniform.Content.Generic.UR
