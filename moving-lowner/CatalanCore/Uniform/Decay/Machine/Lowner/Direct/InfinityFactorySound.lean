module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityFactory
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityPoles
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem infinityInput_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x) (a h : ℚ) :
    (infinityInput bits B.geometry lo hi).Encloses a h
      {InfinityFactors.fromData (B.family.data x) with
        poles := (B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q : ℚ => (q : ℝ))} := by
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  have H : A.Sound := packedArithmetic_sound bits
  have hparameters := H.parameters lo hi x hx a h
  constructor
  · change Ball.Encloses a h (parameters B.geometry.xiIndex) (fun _ => ((B.family.data x).ξ : ℂ))
    simpa only [B.agreement.xi_value] using hparameters B.geometry.xiIndex
  · change Ball.Encloses a h (parameters B.geometry.etaIndex) (fun _ => ((B.family.data x).η : ℂ))
    simpa only [B.agreement.eta_value] using hparameters B.geometry.etaIndex
  · change Ball.Encloses a h (A.scalar parameters B.geometry.A.re) (fun _ => ((B.family.data x).A : ℂ))
    simpa only [B.agreement.leading_value] using H.scalar parameters x a h hparameters B.geometry.A.re
  · have hm (js : List (Fin B.dimension)) :
        List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ)))
          (js.map parameters) (js.map x) := by
      induction js with
      | nil => exact .nil
      | cons j js ih => exact .cons (hparameters j) ih
    change List.Forall₂ _ (B.geometry.branchIndices.map parameters) (B.family.data x).roots
    rw [B.agreement.roots_value]
    exact hm B.geometry.branchIndices
  · have hm (qs : List ℚ) :
        List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ)))
          (qs.map A.rational) (qs.map (fun q : ℚ => (q : ℝ))) := by
      induction qs with
      | nil => exact .nil
      | cons q qs ih =>
        exact .cons (by simpa only [Complex.ofReal_ratCast] using H.rational a h q) ih
    exact hm (B.geometry.simpleHeads++[1,B.geometry.e])

/-- Direct, concrete K/D/S semantics for every row. No independent coefficient
box or additional analytic identity is a hypothesis of this factory theorem. -/
theorem infinityBalls_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2) (level : Bool) :
    let bs := infinityBalls bits B.geometry lo hi a h level
    let I := infinityData (B.family.data x) level
    Ball.Encloses a h bs.1 I.numerator ∧ Ball.Encloses a h bs.2.1 I.denominator ∧
      Ball.Encloses a h bs.2.2 I.radicand := by
  let A := packedArithmetic bits
  have H : A.Sound := packedArithmetic_sound bits
  have hp := infinityInput_encloses bits B lo hi x hx a h
  have hps := InfinityInput.geometry_poles_perm B.agreement x
    (B.algebra lo hi x hx hrows ha).admissible hheads
  exact InfinityInput.packet_encloses_poles H B lo hi (A.parameters lo hi) x a h hx hrows ha hheads
    (H.parameters lo hi x hx a h) (infinityInput bits B.geometry lo hi)
    ((B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q : ℚ => (q : ℝ))) hp hps (A.time a h) (H.time a h) level

#print axioms infinityInput_encloses
#print axioms infinityBalls_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
