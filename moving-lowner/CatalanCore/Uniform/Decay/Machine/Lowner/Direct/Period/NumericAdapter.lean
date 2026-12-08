module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Check
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueCheck
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
open Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.CurveSign

/-- This is definitionally the shared Direct.NumericTest signature from
Row.ValueSound. Its argument is installed once by the common backend. -/
def integralTestOfNumeric
    (numeric : IntegralCertificate → (PieceCertificate → RowFactorTriple) →
      Bool → Bool → RatInterval → Bool)
    (factorLists : KernelCache → (g : SolveAux.GeometryFormat) → SolveAux.Scalar g.unknownCount →
      (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → PieceCertificate → RowFactorTriple) : IntegralTest :=
  fun r lo hi certificate target =>
    r.format.algebraCheck lo hi &&
    finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi &&
      numeric certificate (factorLists r.kernelCache r.format.geometry r.format.values.J lo hi)
        false false target

/-- Residual-only packed tests need no principal-root sign or integral target. -/
def residualTestOfNumeric
    (residual : IntegralCertificate → (PieceCertificate → RowFactorTriple) → Bool)
    (factorLists : KernelCache → (g : SolveAux.GeometryFormat) → SolveAux.Scalar g.unknownCount →
      (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → PieceCertificate → RowFactorTriple) : ResidualTest :=
  fun r lo hi certificate =>
    r.format.algebraCheck lo hi &&
    finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi &&
      residual certificate (factorLists r.kernelCache r.format.geometry r.format.values.J lo hi)

/-- C68's single numeric test serves both sharp endpoint integrals. The family
residual test stays separate and needs no sign or integral component. -/
def checkOfNumeric
    (numeric : IntegralCertificate → (PieceCertificate → RowFactorTriple) →
      Bool → Bool → RatInterval → Bool)
    (factorLists : KernelCache → (g : SolveAux.GeometryFormat) → SolveAux.Scalar g.unknownCount →
      (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → PieceCertificate → RowFactorTriple)
    (cacheCheck : CertifiedRowData → Bool) (residual : ResidualTest) (r : CertifiedRowData) : Bool :=
  check cacheCheck (integralTestOfNumeric numeric factorLists) residual r

end CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
