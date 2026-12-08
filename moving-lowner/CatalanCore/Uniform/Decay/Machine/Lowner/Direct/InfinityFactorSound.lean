module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityFactors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Box.DivisionLists
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
namespace InfinityInput

theorem Encloses.factorList {a h : ℚ} {p : InfinityInput} {g : InfinityFactors}
    (hp : p.Encloses a h g) {A : Arithmetic} (H : A.Sound) {t : Ball}
    (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (m : ℕ) (bs : List Ball) (rs : List ℝ)
    (hrs : List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ))) bs rs) :
    List.Forall₂ (Ball.Encloses a h) (bs.map (p.factor A m t))
      (rs.map (fun (r : ℝ) s => g.factor m (r : ℂ) s)) := by
  induction hrs with
  | nil => exact .nil
  | cons h hs ih => exact .cons (hp.factor H _ ht h m) ih

theorem homogeneousKernel_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    {A : Arithmetic} (H : A.Sound) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (parameters : Fin B.dimension → Ball) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hparameters : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (p : InfinityInput) (ps : List ℝ)
    (hp : p.Encloses a h {InfinityFactors.fromData (B.family.data x) with poles:=ps})
    (t : Ball) (ht : Ball.Encloses a h t (fun s => (s : ℂ))) :
    Ball.Encloses a h (p.kernelBall A B.geometry parameters 2 t)
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ)) := by
  let g := InfinityFactors.fromData (B.family.data x)
  have hn : Ball.Encloses a h (p.numTime A 2 t) (fun s => (g.compactNumPolynomial 2).eval (s : ℂ)) :=
    Arithmetic.encloses_congr (hp.numTime H ht 2) (fun s => (g.compactNumPolynomial_eval 2 s).symm)
  have hd : Ball.Encloses a h (denTime A 2 t) (fun s => (InfinityFactors.compactDenPolynomial 2).eval (s : ℂ)) :=
    Arithmetic.encloses_congr (denTime_encloses H ht 2) (fun s => (InfinityFactors.compactDenPolynomial_eval 2 s).symm)
  have hk := H.homogeneous_polynomials parameters x a h hparameters
    (p.numTime A 2 t) (denTime A 2 t) (g.compactNumPolynomial 2) (InfinityFactors.compactDenPolynomial 2)
    hn hd B.geometry.kernel B.geometry.kernelDegree
  have he := B.kernel_polynomial lo hi x hx hrows ha hheads
  have ho := kernel_order B.agreement x (B.algebra lo hi x hx hrows ha).admissible hheads
  simpa only [InfinityInput.kernelBall,InfinityFactors.homogeneousNumerator,g,he,←ho] using hk
end InfinityInput

theorem infinityBallFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2) (level : Bool) :
    let bs := infinityBallFactors bits B.geometry lo hi a h level
    let I := infinityData (B.family.data x) level
    FactorProductEncloses a h bs.1 I.numerator ∧ FactorProductEncloses a h bs.2.1 I.denominator ∧
      FactorProductEncloses a h bs.2.2 I.radicand := by
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  let p := infinityInput bits B.geometry lo hi
  let t := A.time a h
  let d := B.family.data x
  let g := InfinityFactors.fromData d
  let ps := (B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q : ℚ => (q : ℝ))
  let gp : InfinityFactors := {g with poles:=ps}
  have H : A.Sound := packedArithmetic_sound bits
  have hp : p.Encloses a h gp := infinityInput_encloses bits B lo hi x hx a h
  have ht : Ball.Encloses a h t (fun s => (s : ℂ)) := H.time a h
  have h2 : Ball.Encloses a h (A.rational 2) (fun _ => (2 : ℂ)) := by simpa only [Rat.cast_ofNat] using H.rational a h 2
  have h3 : Ball.Encloses a h (A.rational 3) (fun _ => (3 : ℂ)) := by simpa only [Rat.cast_ofNat] using H.rational a h 3
  have hRoots := hp.factorList H ht 2 p.roots g.roots hp.roots
  have hPoles := hp.factorList H ht 2 p.poles ps hp.poles
  have hD : FactorProductEncloses a h ((A.rational 2)::p.poles.map (p.factor A 2 t)) (g.denominator 2) := by
    refine ⟨(fun _ => (2 : ℂ))::ps.map (fun (r : ℝ) s => g.factor 2 (r : ℂ) s),.cons h2 hPoles,?_⟩
    intro s
    have he := InfinityInput.denominator_perm g ps
      (InfinityInput.geometry_poles_perm B.agreement x (B.algebra lo hi x hx hrows ha).admissible hheads) 2 s
    simpa only [List.map_cons,List.prod_cons,List.map_map,Function.comp_def,InfinityFactors.denominator,InfinityFactors.product,InfinityFactors.factor,InfinityFactors.compactNum] using he
  have hS : FactorProductEncloses a h
      ([p.amplitude,A.betaTip t 2,p.factor A 2 t (p.lower A)]++p.roots.map (p.factor A 2 t)) (g.radicand 2) := by
    refine ⟨[(fun _ => (g.A : ℂ)),(fun s => (betaTipFactor 2 s : ℂ)),g.factor 2 (lowerTip g.ξ g.η)]++
      g.roots.map (fun (r : ℝ) s => g.factor 2 (r : ℂ) s),?_,?_⟩
    · exact List.rel_append (.cons hp.amplitude (.cons (H.betaTip ht 2) (.cons (hp.factor H _ ht (hp.lower H) 2) .nil))) hRoots
    · intro s
      simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,
        List.map_map,Function.comp_def,InfinityFactors.radicand,InfinityFactors.product]
      ring
  let kernel := p.kernelBall A B.geometry parameters 2 t
  let K : ℝ → ℂ := fun s => (g.homogeneousNumerator 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (s : ℂ)
  have hK : Ball.Encloses a h kernel K := InfinityInput.homogeneousKernel_encloses H B lo hi parameters x a h
    hx hrows ha hheads (H.parameters lo hi x hx a h) p ps hp t ht
  have hOM := H.oneMinus ht
  have hEP := H.add a h _ _ _ _ (H.rational a h 1) (H.mul a h _ _ _ _ h2 ht)
  cases level with
  | false =>
    refine ⟨⟨[(fun _ => (2 : ℂ)),(fun _ => (3 : ℂ)),K,(fun s => 1-(s : ℂ)),
      (fun s => 1-(s : ℂ)),(fun s => 1-(s : ℂ)),(fun s => 1+2*(s : ℂ))],?_,?_⟩,hD,hS⟩
    · exact .cons h2 (.cons h3 (.cons hK (.cons hOM (.cons hOM (.cons hOM (.cons (by simpa only [Rat.cast_one] using hEP) .nil))))))
    · intro s
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,infinityData,InfinityFactors.phasePolynomial,
        InfinityFactors.phaseNumerator,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_one,Polynomial.eval_X,FiniteFactors.endpointPolynomial,Polynomial.eval_add]
      dsimp only [K,d,g]
      norm_num
      try simp only [InfinityFactors.compactNumPolynomial_eval]
      ring
  | true =>
    refine ⟨⟨[(fun _ => (2 : ℂ)),(fun _ => (3 : ℂ)),K,g.compactNum 2,(fun s => 1-(s : ℂ))],?_,?_⟩,hD,hS⟩
    · exact .cons h2 (.cons h3 (.cons hK (.cons (hp.numTime H ht 2) (.cons hOM .nil))))
    · intro s
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,infinityData,InfinityFactors.levelPolynomial,
        InfinityFactors.levelNumerator,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
        Polynomial.eval_one,Polynomial.eval_X,InfinityFactors.compactNumPolynomial_eval]
      dsimp only [K,d,g]
      norm_num
      try simp only [InfinityFactors.compactNumPolynomial_eval]
      ring

theorem infinityFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2) (level : Bool) :
    let bs := infinityFactors bits B.geometry lo hi a h level
    let I := infinityData (B.family.data x) level
    FactorProductEncloses a h (bs.1.map factorPayloadBall) I.numerator ∧
      FactorProductEncloses a h (bs.2.1.map factorPayloadBall) I.denominator ∧
      FactorProductEncloses a h (bs.2.2.map factorPayloadBall) I.radicand := by
  have hs := infinityBallFactors_encloses bits B lo hi x a h hx hrows ha hheads level
  exact ⟨factorPayloads_enclose hs.1,factorPayloads_enclose hs.2.1,factorPayloads_enclose hs.2.2⟩

theorem infinityFactors_nonneg (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) (level : Bool) :
    let bs := infinityFactors bits geometry lo hi a h level
    (∀p∈bs.1,0≤p.2) ∧ (∀p∈bs.2.1,0≤p.2) ∧ (∀p∈bs.2.2,0≤p.2) :=
  ⟨factorPayloads_nonneg _,factorPayloads_nonneg _,factorPayloads_nonneg _⟩

#print axioms infinityBallFactors_encloses
#print axioms infinityFactors_encloses
#print axioms infinityFactors_nonneg
end CatalanCore.Uniform.Decay.Machine.Direct
