module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box SolveAux

theorem residualTest_of_literals (r : CertifiedRowData) (g : GeometryFormat) (hg : r.format.geometry=g)
    (J : Scalar g.unknownCount) (hJ : HEq r.format.values.J J)
    (lo hi : Fin r.format.dimension→ℚ) (lo' hi' : Fin g.unknownCount→ℚ)
    (hlo : HEq lo lo') (hhi : HEq hi hi') (c : IntegralCertificate)
    (ha : r.format.algebraCheck lo hi=true)
    (hs : finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi=true)
    (hn : RowPeriod.residualFromPieces ResidualKernel.check c (KernelCache.factors r.kernelCache.bits r.kernelCache g (.reW J) lo' hi')=true) :
    RowPeriod.actualResidualTest KernelCache.certifiedFactory
      (RowPeriod.residualFromPieces ResidualKernel.packedResidualKernel.check) r lo hi c=true := by
  cases hg
  cases hJ
  cases hlo
  cases hhi
  simp only [RowPeriod.actualResidualTest,RowPeriod.residualTestOfNumeric,leafFactors,
    KernelCache.certifiedFactory_factors,KernelCache.fastFactors,ResidualKernel.packedResidualKernel,
    ResidualKernel.ofEstimates,Bool.and_eq_true]
  exact ⟨⟨ha,hs⟩,hn⟩
#print axioms residualTest_of_literals
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
