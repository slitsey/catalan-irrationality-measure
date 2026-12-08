module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FastFactory
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FastKernelInfinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FiniteKernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortProducts
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache

theorem fastKernelEnclosures (H : HomogeneousArithmeticSound) (bits : ℕ) : FastKernelEnclosures bits :=
  ⟨finiteKernel_encloses H bits,fastInfinityKernel_encloses H bits⟩

theorem fastInfinitySDEnclosures (bits : ℕ) : FastInfinitySDEnclosures bits := by
  intro D B lo hi x a h hx hr ha hh level
  simpa only [RadicandFactorsEnclose] using infinityShortSDFactors_encloses bits B lo hi x a h hx hr ha hh level

/-- Complete geometric/analytic factory bundle from the one universal arithmetic
implementation theorem; no solution-specific facts are supplied by a caller. -/
def certifiedFastFactory (H : HomogeneousArithmeticSound) : LeafFactorFactory :=
  fastFactoryOfKernelEnclosures (fastKernelEnclosures H) fastInfinitySDEnclosures

theorem certifiedFastFactory_factors (H : HomogeneousArithmeticSound) :
    (certifiedFastFactory H).factors = fun cache => fastFactors cache.bits cache := rfl

theorem certifiedFastFactory_cacheCheck (H : HomogeneousArithmeticSound) :
    (certifiedFastFactory H).cacheCheck = cacheCheck := rfl

#print axioms fastKernelEnclosures
#print axioms fastInfinitySDEnclosures
#print axioms certifiedFastFactory
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
