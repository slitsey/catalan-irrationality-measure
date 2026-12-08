module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RadicalPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem finitePathPayload_encloses (bits : ℕ) (g : GeometryFormat) (q : Scalar g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) (x : Fin g.unknownCount → ℝ) (hx : InBox lo hi x) (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall (finitePathPayload bits g q lo hi a h))
      ((FiniteFactory.model g q x).path 4) := by
  have hp := finiteDiskInput_encloses g q lo hi x hx
  have he := hp.affineFactor bits a h (rationalDisk 0) 0 (by simpa using rationalDisk_contains 0)
  simpa only [finitePathPayload,sub_zero] using he

private theorem forall₂_dropLast {α β : Type*} {R : α → β → Prop} {ps : List α} {fs : List β}
    (hp : List.Forall₂ R ps fs) : List.Forall₂ R ps.dropLast fs.dropLast := by
  induction hp with
  | nil => exact .nil
  | @cons p f ps fs h hs ih =>
    cases hs with
    | nil => exact .nil
    | cons h' hs' => exact .cons h ih

theorem finiteKFactors_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (q : Scalar B.dimension) (j : ℕ) (c : ℚ)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hh : ∀p∈B.geometry.heads,0<p.2)
    (hc : FiniteFactory.selectionCheck B.geometry q lo hi=true)
    (hk : Ball.Encloses a h
      (factorPayloadBall (composePayload cache (finitePathPayload bits B.geometry q lo hi a h)))
      (fun t => ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).eval
        ((FiniteFactory.model B.geometry q x).path 4 t))) :
    FactorProductEncloses a h ((finiteKFactors bits cache B.geometry q j c lo hi a h).map factorPayloadBall)
      (finiteData (B.family.data x) (q.eval x) j c).numerator := by
  let A := packedArithmetic bits
  have H : A.Sound := packedArithmetic_sound bits
  let p := finiteInput bits B.geometry q lo hi
  let g := FiniteFactory.model B.geometry q x
  let K := (canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)
  let kb := factorPayloadBall (composePayload cache (finitePathPayload bits B.geometry q lo hi a h))
  let t := A.time a h
  have ht := H.time a h
  have hp := finiteInput_encloses bits B.geometry q lo hi x hx a h
  have he := finiteModel_equivalent B q lo hi x hx hr ha hh hc
  have hN := hp.momentFactors H ht 2 j (c:ℂ) K (H.rational a h c) hk
  let exponent := 3+4*j-(4*(if FiniteFactory.atPole B.geometry q then 1 else 0)+2*(if FiniteFactory.atRoot B.geometry q then 1 else 0))
  let otherFactors := (p.momentFactors A 2 j exponent (A.rational c) t Ball.zero).dropLast
  have hpref : List.Forall₂ (Ball.Encloses a h) otherFactors (FiniteInput.momentFunctions g 2 j c K).dropLast := by
    have hex : (FiniteFactory.model B.geometry q x).momentExponent 2 j=exponent := by rfl
    simpa only [otherFactors,p,t,FiniteInput.momentFactors,←List.append_assoc,List.dropLast_concat,hex] using forall₂_dropLast hN
  have hlast : (FiniteInput.momentFunctions g 2 j c K).dropLast ++ [fun s => K.eval (g.path 4 s)] =
      FiniteInput.momentFunctions g 2 j c K := by
    simp only [FiniteInput.momentFunctions,←List.append_assoc,List.dropLast_concat]
  refine ⟨FiniteInput.momentFunctions g 2 j c K,?_,?_⟩
  · have hl := List.rel_append (factorPayloads_forall₂ hpref) (List.Forall₂.cons hk .nil)
    change List.Forall₂ (Ball.Encloses a h) _ ((FiniteInput.momentFunctions g 2 j c K).dropLast ++ [fun s => K.eval (g.path 4 s)]) at hl
    rw [hlast] at hl
    simpa only [finiteKFactors,otherFactors,List.map_append,List.map_cons,List.map_nil] using hl
  · intro s
    exact (FiniteInput.momentFunctions_prod g 2 j c K s).trans (he.momentNumerator 2 j c K s)

#print axioms finitePathPayload_encloses
#print axioms finiteKFactors_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache


