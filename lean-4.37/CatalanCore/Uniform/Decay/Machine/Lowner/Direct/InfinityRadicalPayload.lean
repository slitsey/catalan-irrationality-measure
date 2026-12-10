module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityFactors
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityArgumentsFactory
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RadicalPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem infinityBallRadicalFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x) (a h : ℚ) (level : Bool) :
    let bs := infinityBallFactors bits B.geometry lo hi a h level
    let I := infinityData (B.family.data x) level
    RadicalProductEncloses a h bs.2.2 I.radicand I.radical := by
  let g := InfinityFactors.fromData (B.family.data x)
  refine ⟨InfinityInput.argumentFunctions g 2,?_,?_,?_⟩
  · exact infinityArgumentBalls_encloses bits B lo hi x hx a h
  · intro t
    simp only [InfinityInput.argumentFunctions,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,List.map_map,Function.comp_def,infinityData,InfinityFactors.radicand,InfinityFactors.product]
    ring
  · intro t
    have he : (InfinityInput.argumentFunctions g 2).map (fun f => f t)=InfinityInput.radicalArguments g 2 t := by
      simp only [InfinityInput.argumentFunctions,InfinityInput.radicalArguments,List.map_append,List.map_cons,
        List.map_nil,List.map_map,Function.comp_def]
    rw [he,InfinityInput.radicalArguments_product]
    rfl

theorem infinityRadicalFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x) (a h : ℚ) (level : Bool) :
    let bs := infinityFactors bits B.geometry lo hi a h level
    let I := infinityData (B.family.data x) level
    RadicalProductEncloses a h (bs.2.2.map factorPayloadBall) I.radicand I.radical :=
  factorPayloads_radical_enclose (infinityBallRadicalFactors_encloses bits B lo hi x hx a h level)

theorem infinityRadicandFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ) (hx : InBox lo hi x)
    (_hr : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (_ha : B.algebraCheck lo hi=true) (_hh : ∀p∈B.geometry.heads,0<p.2) (level : Bool) :
    let ps := (infinityFactors bits B.geometry lo hi a h level).2.2.map factorPayloadBall
    let I := infinityData (B.family.data x) level
    ∃fs : List (ℝ → ℂ), List.Forall₂ (Ball.Encloses a h) ps fs ∧
      ∀t,(fs.map (fun f => f t)).prod=I.radicand t ∧
        ((fs.map (fun f => f t)).map Complex.sqrt).prod=I.radical t := by
  obtain ⟨fs,hfs,hS,hR⟩ := infinityRadicalFactors_encloses bits B lo hi x hx a h level
  exact ⟨fs,hfs,fun t => ⟨hS t,hR t⟩⟩

#print axioms infinityRadicandFactors_encloses
#print axioms infinityBallRadicalFactors_encloses
#print axioms infinityRadicalFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
