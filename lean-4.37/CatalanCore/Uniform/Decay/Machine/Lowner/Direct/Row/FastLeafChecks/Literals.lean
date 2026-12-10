module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.LeafChecks.Literals
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Numbers.Box SolveAux

def fastCertificateLeafCheck (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (leaf : ValueLeaf g.unknownCount) (lo hi : Fin g.unknownCount→ℚ)
    (certificate : IntegralCertificate) (imaginary : Bool) : Bool :=
  packedNumericTest certificate (KernelCache.fastFactors bits cache g leaf lo hi)
    imaginary (leafNegate leaf)
    (if leafNegate leaf then ⟨-certificate.target.2,-certificate.target.1⟩ else ⟨certificate.target.1,certificate.target.2⟩)
end CatalanCore.Uniform.Decay.Machine.Direct
