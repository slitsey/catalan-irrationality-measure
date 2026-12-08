module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Actual
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
/-- End integrals use the same design-free literal numeric function. -/
theorem actualIntegralTest_of_parts (factory : LeafFactorFactory) (r : CertifiedRowData)
    (lo hi : Fin r.format.dimension → ℚ) (certificate : IntegralCertificate) (target : RatInterval)
    (algebra : r.format.algebraCheck lo hi=true)
    (selection : finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi=true)
    (numeric : literalValueNumeric factory r.kernelCache r.format.geometry
      (.reW r.format.values.J) lo hi certificate target=true) :
    RowPeriod.actualIntegralTest factory packedNumericTest r lo hi certificate target=true := by
  simp only [RowPeriod.actualIntegralTest,RowPeriod.integralTestOfNumeric,Bool.and_eq_true]
  exact ⟨⟨algebra,selection⟩,numeric⟩

#print axioms actualIntegralTest_of_parts
end CatalanCore.Uniform.Decay.Machine.Direct
