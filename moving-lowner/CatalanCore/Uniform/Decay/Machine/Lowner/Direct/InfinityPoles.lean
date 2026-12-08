module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Box.DivisionLists
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem denominator_perm (g : InfinityFactors) (ps : List ℝ) (hp : ps.Perm g.poles) (m : ℕ) (t : ℝ) :
    ({g with poles:=ps} : InfinityFactors).denominator m t=g.denominator m t := by
  exact congrArg (fun z : ℂ => 2*z) ((hp.map (fun r : ℝ => g.factor m (r : ℂ) t)).prod_eq)

theorem packet_encloses_poles {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    {A : Arithmetic} (H : A.Sound) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (parameters : Fin B.dimension → Ball) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hparameters : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (p : InfinityInput) (ps : List ℝ)
    (hp : p.Encloses a h {InfinityFactors.fromData (B.family.data x) with poles:=ps})
    (hps : ps.Perm (InfinityFactors.fromData (B.family.data x)).poles)
    (t : Ball) (ht : Ball.Encloses a h t (fun s => (s : ℂ))) (level : Bool) :
    let bs := p.packet A B.geometry parameters t level
    let I := infinityData (B.family.data x) level
    Ball.Encloses a h bs.1 I.numerator ∧ Ball.Encloses a h bs.2.1 I.denominator ∧
      Ball.Encloses a h bs.2.2 I.radicand := by
  let d := B.family.data x
  let g := InfinityFactors.fromData d
  let gp : InfinityFactors := {g with poles:=ps}
  have hn : Ball.Encloses a h (p.numTime A 2 t) (fun s => (g.compactNumPolynomial 2).eval (s : ℂ)) :=
    Arithmetic.encloses_congr (hp.numTime H ht 2) (fun s => (g.compactNumPolynomial_eval 2 s).symm)
  have hd : Ball.Encloses a h (denTime A 2 t) (fun s => (InfinityFactors.compactDenPolynomial 2).eval (s : ℂ)) :=
    Arithmetic.encloses_congr (denTime_encloses H ht 2) (fun s => (InfinityFactors.compactDenPolynomial_eval 2 s).symm)
  have hk := H.homogeneous_polynomials parameters x a h hparameters
    (p.numTime A 2 t) (denTime A 2 t) (g.compactNumPolynomial 2) (InfinityFactors.compactDenPolynomial 2)
    hn hd B.geometry.kernel B.geometry.kernelDegree
  have he := B.kernel_polynomial lo hi x hx hrows ha hheads
  have ho := kernel_order B.agreement x (B.algebra lo hi x hx hrows ha).admissible hheads
  have hK : Ball.Encloses a h (p.kernelBall A B.geometry parameters 2 t)
      (fun s => (gp.homogeneousNumerator 2 (InfinityFactors.numeratorOrder d)
        ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (s : ℂ)) := by
    have hnum : gp.compactNumPolynomial 2=g.compactNumPolynomial 2 := rfl
    simpa only [kernelBall,InfinityFactors.homogeneousNumerator,hnum,d,he,←ho] using hk
  have hD : Ball.Encloses a h (p.denominator A 2 t) (g.denominator 2) :=
    Arithmetic.encloses_congr (hp.denominator H ht 2) (fun s => denominator_perm g ps hps 2 s)
  have hS : Ball.Encloses a h (p.radicand A 2 t) (g.radicand 2) := hp.radicand H ht 2
  have hP := hp.phaseNumerator H ht 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ)) hK
  have hL := hp.levelNumerator H ht 2 (InfinityFactors.numeratorOrder d)
    ((canceledCritical d).map (algebraMap ℝ ℂ)) hK
  cases level with
  | false => exact ⟨hP,hD,hS⟩
  | true => exact ⟨hL,hD,hS⟩

/-- Finite-set ordering in allPoles is irrelevant to the direct product. -/
theorem geometry_poles_perm {geometry : GeometryFormat} {f : AlgebraicFamily geometry.unknownCount}
    (h : GeometryMatches geometry f) (x : Fin geometry.unknownCount → ℝ)
    (ha : (f.data x).Admissible) (hheads : ∀p∈geometry.heads,0<p.2) :
    ((geometry.simpleHeads++[1,geometry.e]).map (fun q : ℚ => (q : ℝ))).Perm (InfinityFactors.fromData (f.data x)).poles := by
  classical
  have hs : (geometry.simpleHeads.map (fun q : ℚ => (q : ℝ))).Perm (Lowner.Integrals.distinctPoles (f.data x)).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.Nodup.map Rat.cast_injective (List.nodup_dedup (0::geometry.heads.map Prod.fst))
    · exact Finset.nodup_toList _
    · rw [List.toFinset_map,h.distinctPoles_image x ha hheads]
      simp [KernelAux.simpleSet]
  have he : (f.data x).e=(geometry.e : ℝ) := by
    change (f.endpoint : ℝ)=(geometry.e : ℝ)
    rw [h.endpoint]
  simpa only [List.map_append,List.map_cons,List.map_nil,Rat.cast_one,
    InfinityFactors.fromData,allPoles,he] using hs.append (List.Perm.refl [1,(geometry.e : ℝ)])

#print axioms packet_encloses_poles
#print axioms geometry_poles_perm
end CatalanCore.Uniform.Decay.Machine.Direct.InfinityInput
