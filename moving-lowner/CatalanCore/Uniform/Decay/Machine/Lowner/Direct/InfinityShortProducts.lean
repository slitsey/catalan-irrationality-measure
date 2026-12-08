module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortEnclose
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RadicalPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
namespace InfinityDiskInput

theorem Encloses.factorList {p : InfinityDiskInput} {g : InfinityFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) (ds : List Lowner.Numbers.Enclosures.Sheet.Disk) (rs : List ℝ)
    (hr : List.Forall₂ (fun d (r:ℝ)=>d.Contains (r:ℂ)) ds rs) :
    List.Forall₂ (Ball.Encloses a h) ((ds.map (p.affineFactor bits a h)).map factorPayloadBall)
      (rs.map (fun (r:ℝ)=>g.factor 2 (r:ℂ))) := by
  induction hr with
  | nil => exact .nil
  | cons hd hs ih => exact .cons (hp.affineFactor bits a h _ _ hd) ih

theorem Encloses.shortDenominatorFactors {p : InfinityDiskInput} {g : InfinityFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) :
    FactorProductEncloses a h ((p.shortDenominatorFactors bits a h).map factorPayloadBall) (g.denominator 2) := by
  refine ⟨(fun _=>(2:ℂ))::g.poles.map (fun (r:ℝ)=>g.factor 2 (r:ℂ)),?_,?_⟩
  · exact .cons (Short.diskPayload_encloses bits (rationalDisk 2) _ (rationalDisk_contains 2))
      (hp.factorList bits a h p.poles g.poles hp.poles)
  · intro t
    simp only [List.map_cons,List.prod_cons,List.map_map,Function.comp_def,InfinityFactors.denominator,InfinityFactors.product]

theorem Encloses.shortRadicandFactors {p : InfinityDiskInput} {g : InfinityFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) :
    RadicalProductEncloses a h ((p.shortRadicandFactors bits a h).map factorPayloadBall)
      (g.radicand 2) (g.radical 2) := by
  refine ⟨InfinityInput.argumentFunctions g 2,?_,?_,?_⟩
  · exact List.rel_append (.cons (Short.diskPayload_encloses bits p.amplitude _ hp.amplitude)
      (.cons (tipPayload_encloses bits a h) (.cons (hp.affineFactor bits a h p.lower _ hp.lower) .nil)))
      (hp.factorList bits a h p.roots g.roots hp.roots)
  · intro t
    simp only [InfinityInput.argumentFunctions,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,List.map_map,Function.comp_def,InfinityFactors.radicand,InfinityFactors.product]
    ring
  · intro t
    have he : (InfinityInput.argumentFunctions g 2).map (fun f=>f t)=InfinityInput.radicalArguments g 2 t := by
      simp only [InfinityInput.argumentFunctions,InfinityInput.radicalArguments,List.map_append,List.map_cons,
        List.map_nil,List.map_map,Function.comp_def]
    rw [he,InfinityInput.radicalArguments_product]
end InfinityDiskInput

theorem infinityShortSDFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (a h : ℚ) (hx : InBox lo hi x) (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hh : ∀p∈B.geometry.heads,0<p.2) (level : Bool) :
    let bs:=infinityShortSDFactors bits B.geometry lo hi a h
    let I:=infinityData (B.family.data x) level
    FactorProductEncloses a h (bs.1.map factorPayloadBall) I.denominator ∧
    ∃fs : List (ℝ→ℂ), List.Forall₂ (Ball.Encloses a h) (bs.2.map factorPayloadBall) fs ∧
      ∀t,(fs.map (fun f=>f t)).prod=I.radicand t ∧ ((fs.map (fun f=>f t)).map Complex.sqrt).prod=I.radical t := by
  let g:=InfinityFactors.fromData (B.family.data x)
  let ps:=(B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q:ℚ=>(q:ℝ))
  have hp:=infinityDiskInput_encloses B lo hi x hx
  have hD:=hp.shortDenominatorFactors bits a h
  have hS:=hp.shortRadicandFactors bits a h
  constructor
  · obtain ⟨fs,hfs,hprod⟩:=hD
    refine ⟨fs,hfs,fun t=>(hprod t).trans ?_⟩
    exact InfinityInput.denominator_perm g ps
      (InfinityInput.geometry_poles_perm B.agreement x (B.algebra lo hi x hx hr ha).admissible hh) 2 t
  · obtain ⟨fs,hfs,hprod,hroot⟩:=hS
    exact ⟨fs,hfs,fun t=>⟨hprod t,hroot t⟩⟩

#print axioms infinityShortSDFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
