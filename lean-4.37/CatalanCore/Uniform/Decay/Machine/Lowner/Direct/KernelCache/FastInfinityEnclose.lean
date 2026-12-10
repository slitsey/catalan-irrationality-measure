module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FastInfinitySound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortEnclose
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem fastInfinityKFactors_sound {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ) (hx : InBox lo hi x) (level : Bool)
    (hk : Ball.Encloses a h (factorPayloadBall (fastInfinityKernelPayload bits cache B.geometry lo hi a h))
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ))) :
    FactorProductEncloses a h ((fastInfinityKFactors bits cache B.geometry lo hi a h level).map factorPayloadBall)
      (infinityData (B.family.data x) level).numerator := by
  have hp := infinityDiskInput_encloses B lo hi x hx
  have hn : Ball.Encloses a h
      (factorPayloadBall ((infinityDiskInput B.geometry lo hi).numPayload bits a h))
      ((InfinityFactors.fromData (B.family.data x)).compactNum 2) := by
    apply Arithmetic.encloses_congr (hp.numPayload bits a h)
    intro s
    rfl
  have hom : Ball.Encloses a h (factorPayloadBall (InfinityDiskInput.linearPayload bits a h 1 (-1)))
      (fun s => 1-(s:ℂ)) := by
    simpa only [Rat.cast_one,Rat.cast_neg,neg_one_mul,sub_eq_add_neg] using
      InfinityDiskInput.linearPayload_encloses bits a h 1 (-1)
  have hep : Ball.Encloses a h (factorPayloadBall (InfinityDiskInput.linearPayload bits a h 1 2))
      (fun s => 1+2*(s:ℂ)) := by
    simpa only [Rat.cast_one,Rat.cast_ofNat] using InfinityDiskInput.linearPayload_encloses bits a h 1 2
  exact fastInfinityKFactors_encloses bits cache B lo hi x a h level hk hn hom hep

#print axioms fastInfinityKFactors_sound
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
