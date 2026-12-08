module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Runtime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.PayloadData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache

def composePayload (cache : KernelCache) (z : CoefficientData×ℚ) : CoefficientData×ℚ :=
  payload (cache.compose (packedFactor z))

def homogeneousPayload (cache : KernelCache) (z d : CoefficientData×ℚ) : CoefficientData×ℚ :=
  payload (cache.homogeneous (packedFactor z) (packedFactor d))

end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
