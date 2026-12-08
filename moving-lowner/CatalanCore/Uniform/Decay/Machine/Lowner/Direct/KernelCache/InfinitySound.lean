module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityRadicalPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem infinityKFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ) (hx : InBox lo hi x) (level : Bool)
    (hk : Ball.Encloses a h (factorPayloadBall (infinityKernelPayload bits cache B.geometry lo hi a h))
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ))) :
    FactorProductEncloses a h ((infinityKFactors bits cache B.geometry lo hi a h level).map factorPayloadBall)
      (infinityData (B.family.data x) level).numerator := by
  let A := packedArithmetic bits
  let p := infinityInput bits B.geometry lo hi
  let t := A.time a h
  let d := B.family.data x
  let g := InfinityFactors.fromData d
  let ps := (B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q : ℚ => (q : ℝ))
  let gp : InfinityFactors := {g with poles:=ps}
  have H : A.Sound := packedArithmetic_sound bits
  have hp : p.Encloses a h gp := infinityInput_encloses bits B lo hi x hx a h
  have ht := H.time a h
  have h2 : Ball.Encloses a h (A.rational 2) (fun _ => (2 : ℂ)) := by simpa only [Rat.cast_ofNat] using H.rational a h 2
  have h3 : Ball.Encloses a h (A.rational 3) (fun _ => (3 : ℂ)) := by simpa only [Rat.cast_ofNat] using H.rational a h 3
  let K : ℝ → ℂ := fun s => (g.homogeneousNumerator 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (s : ℂ)
  have hOM := H.oneMinus ht
  have hEP := H.add a h _ _ _ _ (H.rational a h 1) (H.mul a h _ _ _ _ h2 ht)
  have hn : Ball.Encloses a h (factorPayloadBall (ballFactorPayload (p.numTime A 2 t))) (g.compactNum 2) := by
    apply Arithmetic.encloses_congr (ballFactorPayload_encloses (hp.numTime H ht 2))
    intro s
    rfl
  cases level with
  | false =>
    refine ⟨[(fun _ => (2 : ℂ)),(fun _ => (3 : ℂ)),K,(fun s => 1-(s : ℂ)),
      (fun s => 1-(s : ℂ)),(fun s => 1-(s : ℂ)),(fun s => 1+2*(s : ℂ))],?_,?_⟩
    · have hl := List.Forall₂.cons (ballFactorPayload_encloses h2)
        (.cons (ballFactorPayload_encloses h3) (.cons hk
        (.cons (ballFactorPayload_encloses hOM) (.cons (ballFactorPayload_encloses hOM)
        (.cons (ballFactorPayload_encloses hOM) (.cons (ballFactorPayload_encloses
          (by simpa only [Rat.cast_one] using hEP)) .nil))))))
      simpa [infinityKFactors,ballFactorPayloads] using hl
    · intro s
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,infinityData,InfinityFactors.phasePolynomial,
        InfinityFactors.phaseNumerator,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_one,Polynomial.eval_X,FiniteFactors.endpointPolynomial,Polynomial.eval_add]
      dsimp only [K,d,g]
      norm_num
      try simp only [InfinityFactors.compactNumPolynomial_eval]
      ring
  | true =>
    refine ⟨[(fun _ => (2 : ℂ)),(fun _ => (3 : ℂ)),K,g.compactNum 2,(fun s => 1-(s : ℂ))],?_,?_⟩
    · have hl := List.Forall₂.cons (ballFactorPayload_encloses h2)
        (.cons (ballFactorPayload_encloses h3) (.cons hk
        (.cons hn (.cons (ballFactorPayload_encloses hOM) .nil))))
      simpa [infinityKFactors,ballFactorPayloads] using hl
    · intro s
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,infinityData,InfinityFactors.levelPolynomial,
        InfinityFactors.levelNumerator,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_one,Polynomial.eval_X,InfinityFactors.compactNumPolynomial_eval]
      dsimp only [K,d,g]
      norm_num
      try simp only [InfinityFactors.compactNumPolynomial_eval]
      ring

#print axioms infinityKFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
