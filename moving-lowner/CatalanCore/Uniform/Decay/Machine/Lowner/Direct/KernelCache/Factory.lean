module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FiniteSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.InfinitySound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box

/-- The arithmetic implementation seam. Both fields consume the same once-per-row
cache receipt and the actual solution's source/sharp box memberships. -/
structure KernelEnclosures (bits : ℕ) : Prop where
  finite : ∀ {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (cache : KernelCache) (B : BoxFormat D) (sourceLo sourceHi lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ),
    InBox sourceLo sourceHi x → InBox lo hi x → (∀e∈B.geometry.characteristicRows,e.eval x=0) →
    B.algebraCheck lo hi=true → (∀p∈B.geometry.heads,0<p.2) →
    cacheCheck cache B.geometry sourceLo sourceHi=true → ∀q : Scalar B.dimension,
    Ball.Encloses a h (factorPayloadBall (composePayload cache (finitePathPayload bits B.geometry q lo hi a h)))
      (fun t => ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).eval
        ((FiniteFactory.model B.geometry q x).path 4 t))
  infinity : ∀ {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (cache : KernelCache) (B : BoxFormat D) (sourceLo sourceHi lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ),
    InBox sourceLo sourceHi x → InBox lo hi x → (∀e∈B.geometry.characteristicRows,e.eval x=0) →
    B.algebraCheck lo hi=true → (∀p∈B.geometry.heads,0<p.2) →
    cacheCheck cache B.geometry sourceLo sourceHi=true →
    Ball.Encloses a h (factorPayloadBall (infinityKernelPayload bits cache B.geometry lo hi a h))
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ))

def factoryAtBits (bits : ℕ) (H : KernelEnclosures bits) : LeafFactorFactory where
  cacheCheck := cacheCheck
  factors := factors bits
  encloses := by
    intro D cache B leaf sourceLo sourceHi lo hi x pc hsource hx hr ha hh hcache hc
    have hK := H.finite cache B sourceLo sourceHi lo hi x pc.a pc.h hsource hx hr ha hh hcache
    have hI := H.infinity cache B sourceLo sourceHi lo hi x pc.a pc.h hsource hx hr ha hh hcache
    cases leaf with
    | reW q =>
      have hN := finiteKFactors_encloses bits cache B q 1 1 lo hi x pc.a pc.h hx hr ha hh hc (hK q)
      have hs := finiteShortSDFactors_encloses bits B q 1 1 lo hi x pc.a pc.h hx hr ha hh hc
      simpa only [FactorsEnclose,RadicandFactorsEnclose,factors,leafData,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using And.intro hN (And.intro hs.1 hs.2)
    | imW q =>
      have hN := finiteKFactors_encloses bits cache B q 1 1 lo hi x pc.a pc.h hx hr ha hh hc (hK q)
      have hs := finiteShortSDFactors_encloses bits B q 1 1 lo hi x pc.a pc.h hx hr ha hh hc
      simpa only [FactorsEnclose,RadicandFactorsEnclose,factors,leafData,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using And.intro hN (And.intro hs.1 hs.2)
    | V q =>
      have hN := finiteKFactors_encloses bits cache B q 2 (1/2) lo hi x pc.a pc.h hx hr ha hh hc (hK q)
      have hs := finiteShortSDFactors_encloses bits B q 2 (1/2) lo hi x pc.a pc.h hx hr ha hh hc
      simpa only [FactorsEnclose,RadicandFactorsEnclose,factors,leafData,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using And.intro hN (And.intro hs.1 hs.2)
    | rePhaseInf =>
      have hN := infinityKFactors_encloses bits cache B lo hi x pc.a pc.h hx false hI
      have hs := infinityFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh false
      exact ⟨hN,hs.2.1,infinityRadicandFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh false⟩
    | imPhaseInf =>
      have hN := infinityKFactors_encloses bits cache B lo hi x pc.a pc.h hx false hI
      have hs := infinityFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh false
      exact ⟨hN,hs.2.1,infinityRadicandFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh false⟩
    | L =>
      have hN := infinityKFactors_encloses bits cache B lo hi x pc.a pc.h hx true hI
      have hs := infinityFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh true
      exact ⟨hN,hs.2.1,infinityRadicandFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh true⟩

/-- Each call uses the precision of its supplied cache, so sharp endpoint
caches can use more bits than the row-wide cache with the same factory. -/
def factoryOfKernelEnclosures (H : ∀bits,KernelEnclosures bits) : LeafFactorFactory where
  cacheCheck := cacheCheck
  factors := fun cache => factors cache.bits cache
  encloses := by
    intro D cache B leaf sourceLo sourceHi lo hi x pc hsource hx hr ha hh hcache hc
    exact (factoryAtBits cache.bits (H cache.bits)).encloses cache B leaf sourceLo sourceHi lo hi x pc
      hsource hx hr ha hh hcache hc

#print axioms factoryAtBits
#print axioms factoryOfKernelEnclosures
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
