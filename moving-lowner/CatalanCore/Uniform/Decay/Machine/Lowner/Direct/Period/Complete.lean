module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Actual
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualNumeric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
open Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.CurveSign

/-- One common packed period checker; only data varies between rows. -/
def packedPeriodCheck (factory : LeafFactorFactory) (numeric : NumericTest)
    (pieceTest : PieceCertificate → RowFactorTriple → Bool) (r : CertifiedRowData) : Bool :=
  actualPeriodCheck factory numeric (actualResidualTest factory (residualFromPieces pieceTest)) r

/-- The only remaining implementation inputs are the universal packed integral
and packed piece theorems; all path, row and interval proofs are internal. -/
theorem packedPeriodCheck_sound (factory : LeafFactorFactory) (numeric : NumericTest)
    (hNumeric : NumericSound numeric) (pieceTest : PieceCertificate → RowFactorTriple → Bool)
    (V : PieceCertificate → ℝ → ℂ) (C : PieceCertificate → RowFactorTriple → ℝ)
    (hPiece : ∀ p factors,pieceTest p factors=true → (p.delta:ℝ)<1 ∧
      ∀ I : IntegralData,FactorsEnclose p.a p.h factors I →
        ∀ t∈Set.Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ),
          ‖1-(V p t)^2*(I.denominator t)^2*I.radicand t‖ ≤ (p.delta:ℝ) ∧
          ‖I.numerator t*V p t‖ ≤ C p factors)
    (r : CertifiedRowData)
    (hcache : factoryCacheCheck factory r=true)
    (hProgram : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (hCheck : packedPeriodCheck factory numeric pieceTest r=true) : ExactSolution r.format r.lo r.hi :=
  actualPeriodCheck_sound factory numeric hNumeric _
    (actualResidualTest_sound factory _ (residualFromPieces_sound pieceTest V C hPiece)) r hcache hProgram hCheck

#print axioms packedPeriodCheck_sound
end CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
