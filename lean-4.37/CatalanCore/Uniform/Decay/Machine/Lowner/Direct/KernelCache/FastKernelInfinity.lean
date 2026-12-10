module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.ArithmeticInterface
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FastInfinityPhysical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortEnclose
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortValid
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PackedFactorEnclose
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem fastInfinityKernel_encloses (H : HomogeneousArithmeticSound) {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (sourceLo sourceHi lo hi : Fin B.dimension→ℚ)
    (x : Fin B.dimension→ℝ) (a h : ℚ) (hsource : InBox sourceLo sourceHi x) (hx : InBox lo hi x)
    (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true)
    (hh : ∀p∈B.geometry.heads,0<p.2) (hc : cacheCheck cache B.geometry sourceLo sourceHi=true) :
    Ball.Encloses a h (factorPayloadBall (fastInfinityKernelPayload bits cache B.geometry lo hi a h))
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s:ℂ)) := by
  let p := infinityDiskInput B.geometry lo hi
  let g := InfinityFactors.fromData (B.family.data x)
  let cs := List.ofFn (fun j : Fin (B.geometry.kernelDegree+1) =>
    ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).coeff j.val)
  have hcs := cache.check_physical_at B sourceLo sourceHi lo hi x hsource hx hr ha hh hc
  have hp := infinityDiskInput_encloses B lo hi x hx
  have hn : Ball.Encloses a h (factorPayloadBall (p.numPayload bits a h))
      (fun s => (g.compactNumPolynomial 2).eval (s:ℂ)) := by
    apply Arithmetic.encloses_congr (hp.numPayload bits a h)
    intro s
    simp only [InfinityFactors.compactNumPolynomial_eval,InfinityFactors.compactNum]
    rfl
  have hd : Ball.Encloses a h (factorPayloadBall (InfinityDiskInput.denPayload bits a h))
      (fun s => (InfinityFactors.compactDenPolynomial 2).eval (s:ℂ)) :=
    Arithmetic.encloses_congr (InfinityDiskInput.denPayload_encloses bits a h)
      (fun s => (InfinityFactors.compactDenPolynomial_eval 2 s).symm)
  have hzv := p.numPayload_valid bits a h
  have hdv := InfinityDiskInput.denPayload_valid bits a h
  have hrz : 0≤(p.numPayload bits a h).2 := add_nonneg (le_max_right _ _) (Short.error_nonneg _ _)
  have hrd : 0≤(InfinityDiskInput.denPayload bits a h).2 := add_nonneg (le_max_right _ _) (Short.error_nonneg _ _)
  have hzn := KernelPoint.packedFactor_encloses (p.numPayload bits a h) _ hzv hrz hn
  have hdn := KernelPoint.packedFactor_encloses (InfinityDiskInput.denPayload bits a h) _ hdv hrd hd
  apply fastInfinityKernel_physical_encloses bits cache B lo hi x a h hx hr ha hh
  apply payload_encloses
  intro t ht u hu he
  exact H cache cs _ _ hzv hdv hcs.2 u _ _ hu (hzn t ht u hu he) (hdn t ht u hu he)

#print axioms fastInfinityKernel_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
