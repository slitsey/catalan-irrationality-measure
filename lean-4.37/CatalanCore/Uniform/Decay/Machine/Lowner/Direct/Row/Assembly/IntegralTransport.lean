module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.CurveSign

theorem integralTest_of_literals (r : CertifiedRowData) (g : GeometryFormat) (hg : r.format.geometry=g)
    (J : Scalar g.unknownCount) (hJ : HEq r.format.values.J J)
    (lo hi : Fin r.format.dimension→ℚ) (lo' hi' : Fin g.unknownCount→ℚ)
    (hlo : HEq lo lo') (hhi : HEq hi hi') (c : IntegralCertificate) (target : RatInterval)
    (ha : r.format.algebraCheck lo hi=true)
    (hs : finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi=true)
    (hn : packedNumericTest c (KernelCache.factors r.kernelCache.bits r.kernelCache g (.reW J) lo' hi')
      false false target=true) :
    RowPeriod.actualIntegralTest KernelCache.certifiedFactory packedNumericTest r lo hi c target=true := by
  cases hg
  cases hJ
  cases hlo
  cases hhi
  simp only [RowPeriod.actualIntegralTest,RowPeriod.integralTestOfNumeric,leafFactors,
    KernelCache.certifiedFactory_factors,Bool.and_eq_true]
  exact ⟨⟨ha,hs⟩,hn⟩

theorem fast_reW_checked (cache : KernelCache) (g : GeometryFormat) (J : Scalar g.unknownCount)
    (lo hi : Fin g.unknownCount→ℚ) (c : IntegralCertificate) (target : RatInterval)
    (h : packedNumericTest c (KernelCache.factors cache.bits cache g (.reW J) lo hi) false false target=true) :
    packedNumericTest c (KernelCache.fastFactors cache.bits cache g (.reW J) lo hi) false false target=true := h

#print axioms fast_reW_checked
#print axioms integralTest_of_literals
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
