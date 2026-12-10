module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem fastInfinityKFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ) (level : Bool)
    (hk : Ball.Encloses a h (factorPayloadBall (fastInfinityKernelPayload bits cache B.geometry lo hi a h))
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ)))
    (hn : Ball.Encloses a h (factorPayloadBall ((infinityDiskInput B.geometry lo hi).numPayload bits a h))
      ((InfinityFactors.fromData (B.family.data x)).compactNum 2))
    (hom : Ball.Encloses a h (factorPayloadBall (InfinityDiskInput.linearPayload bits a h 1 (-1)))
      (fun s => 1-(s:ℂ)))
    (hep : Ball.Encloses a h (factorPayloadBall (InfinityDiskInput.linearPayload bits a h 1 2))
      (fun s => 1+2*(s:ℂ))) :
    FactorProductEncloses a h ((fastInfinityKFactors bits cache B.geometry lo hi a h level).map factorPayloadBall)
      (infinityData (B.family.data x) level).numerator := by
  let p := infinityDiskInput B.geometry lo hi
  let d := B.family.data x
  let g := InfinityFactors.fromData d
  let K : ℝ → ℂ := fun s => (g.homogeneousNumerator 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (s : ℂ)
  have h2 : Ball.Encloses a h (factorPayloadBall (Short.diskPayload bits (rationalDisk 2))) (fun _ => (2:ℂ)) := by
    exact Short.diskPayload_encloses bits _ _ (by simpa only [Rat.cast_ofNat] using rationalDisk_contains 2)
  have h3 : Ball.Encloses a h (factorPayloadBall (Short.diskPayload bits (rationalDisk 3))) (fun _ => (3:ℂ)) := by
    exact Short.diskPayload_encloses bits _ _ (by simpa only [Rat.cast_ofNat] using rationalDisk_contains 3)
  cases level with
  | false =>
    refine ⟨[(fun _ => (2:ℂ)),(fun _ => (3:ℂ)),K,(fun s => 1-(s:ℂ)),
      (fun s => 1-(s:ℂ)),(fun s => 1-(s:ℂ)),(fun s => 1+2*(s:ℂ))],?_,?_⟩
    · have hl := List.Forall₂.cons h2 (.cons h3 (.cons hk (.cons hom (.cons hom (.cons hom (.cons hep .nil))))))
      simpa [fastInfinityKFactors] using hl
    · intro s
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,infinityData,InfinityFactors.phasePolynomial,
        InfinityFactors.phaseNumerator,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_one,Polynomial.eval_X,FiniteFactors.endpointPolynomial,Polynomial.eval_add]
      dsimp only [K,d,g]
      norm_num
      try simp only [InfinityFactors.compactNumPolynomial_eval]
      ring
  | true =>
    refine ⟨[(fun _ => (2:ℂ)),(fun _ => (3:ℂ)),K,g.compactNum 2,(fun s => 1-(s:ℂ))],?_,?_⟩
    · have hl := List.Forall₂.cons h2 (.cons h3 (.cons hk (.cons hn (.cons hom .nil))))
      simpa [fastInfinityKFactors] using hl
    · intro s
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,infinityData,InfinityFactors.levelPolynomial,
        InfinityFactors.levelNumerator,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_one,Polynomial.eval_X,InfinityFactors.compactNumPolynomial_eval]
      dsimp only [K,d,g]
      norm_num
      try simp only [InfinityFactors.compactNumPolynomial_eval]
      ring

#print axioms fastInfinityKFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
