module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLaw
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil

/-! # The Beta-Cauchy content law at the row guard

`betaLawG : ContentLaw BetaScheme betaGuard`: the law of `BetaLaw.lean` with the type's own guard
(the paper's row guard) as `Covers`.  `betaLawValuation_eq_gauss` is the valuation as the Gauss
valuation of the formal pencil at every prime, without the bulk range.  Pure arithmetic; no frozen
module is imported.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric GaussField Filter

noncomputable section

/-- The paper's row guard (matched rows, `2g < n`). -/
def betaGuard (S : BetaScheme) : Prop := S.Covers ∧ betaMatched S ∧ 2 * S.g < S.n

instance (S : BetaScheme) : Decidable (betaGuard S) := by
  unfold betaGuard
  infer_instance

/-- The Beta-Cauchy content law at the row guard. -/
def betaLawG : ContentLaw BetaScheme betaGuard where
  compile := BetaScheme.compile
  scale := betaLaw.scale
  scale_tendsto := fun S _ => betaLaw_scale_tendsto S
  valuation := betaLawValuation
  bulk := betaLawBulk

theorem betaLawG_scale (S : BetaScheme) (k : ℕ) :
    betaLawG.scale S k = betaDilationStride S * (k + 1) := rfl

theorem betaLawG_scale_pos (S : BetaScheme) (k : ℕ) : 0 < betaLawG.scale S k :=
  Nat.mul_pos (betaDilationStride_pos S) k.succ_pos

theorem betaLawG_scale_ok (S : BetaScheme) (k : ℕ) : S.ScaleOK (betaLawG.scale S k) :=
  betaLaw_scale_ok S k

/-- BT-val. The valuation is the Gauss valuation of the formal pencil at every prime. -/
theorem betaLawValuation_eq_gauss (S : BetaScheme) (n p : ℕ) [hp : Fact p.Prime]
    (hS : S.Covers) (hM : betaMatched S) (hn : S.ScaleOK n) :
    betaLawValuation S n p = gaussVal p Unit (betaRawGaussMatrix p S n).det := by
  unfold betaLawValuation
  rw [dif_pos hp.out]
  simp [betaCompiledAt_compile p S n hS hM hn, BetaCompiledPencil.det]

end

end CatalanCore.Uniform.Content.Generic.UR
