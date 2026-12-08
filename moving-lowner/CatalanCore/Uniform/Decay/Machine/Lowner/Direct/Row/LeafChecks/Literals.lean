module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Numbers.Box SolveAux
/-- Frozen C82 literal receipt, with unnegated certificate targets. -/
def certificateLeafCheck (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (leaf : ValueLeaf g.unknownCount) (lo hi : Fin g.unknownCount → ℚ)
    (certificate : IntegralCertificate) (imaginary : Bool) : Bool :=
  packedNumericTest certificate (KernelCache.factors bits cache g leaf lo hi)
    imaginary false ⟨certificate.target.1,certificate.target.2⟩
end CatalanCore.Uniform.Decay.Machine.Direct
