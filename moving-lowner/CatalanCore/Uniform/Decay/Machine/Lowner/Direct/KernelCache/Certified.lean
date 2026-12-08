module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FastComplete
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Sound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache

/-- The actual cache-aware factory: the universal arithmetic theorem is
instantiated here once, and no analytic or per-row proof is an input. -/
def certifiedFactory : LeafFactorFactory := certifiedFastFactory homogeneousArithmeticSound

theorem certifiedFactory_factors :
    certifiedFactory.factors = fun cache => fastFactors cache.bits cache := rfl

theorem certifiedFactory_cacheCheck : certifiedFactory.cacheCheck = cacheCheck := rfl

#print axioms certifiedFactory
#print axioms certifiedFactory_factors
#print axioms certifiedFactory_cacheCheck
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
