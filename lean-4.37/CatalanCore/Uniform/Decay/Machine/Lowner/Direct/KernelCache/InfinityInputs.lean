module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem infinityInputPayloads_enclose {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x) (a h : ℚ) :
    let A := packedArithmetic bits
    let p := infinityInput bits B.geometry lo hi
    let t := A.time a h
    let g := InfinityFactors.fromData (B.family.data x)
    Ball.Encloses a h (factorPayloadBall (ballFactorPayload (p.numTime A 2 t)))
      (fun s => (g.compactNumPolynomial 2).eval (s : ℂ)) ∧
    Ball.Encloses a h (factorPayloadBall (ballFactorPayload (InfinityInput.denTime A 2 t)))
      (fun s => (InfinityFactors.compactDenPolynomial 2).eval (s : ℂ)) := by
  let A := packedArithmetic bits
  have H : A.Sound := packedArithmetic_sound bits
  let ps := (B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q : ℚ => (q : ℝ))
  have hp := infinityInput_encloses bits B lo hi x hx a h
  have ht := H.time a h
  constructor
  · apply ballFactorPayload_encloses
    exact Arithmetic.encloses_congr (hp.numTime H ht 2)
      (fun s => by simp only [InfinityFactors.compactNumPolynomial_eval,InfinityFactors.compactNum])
  · apply ballFactorPayload_encloses
    exact Arithmetic.encloses_congr (InfinityInput.denTime_encloses H ht 2)
      (fun s => (InfinityFactors.compactDenPolynomial_eval 2 s).symm)

#print axioms infinityInputPayloads_enclose
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
