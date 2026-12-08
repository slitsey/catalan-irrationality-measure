module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteSelection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteAgreement
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityPoles
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
set_option maxHeartbeats 800000

theorem finiteInput_encloses (bits : ℕ) (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) (x : Fin geometry.unknownCount → ℝ)
    (hx : InBox lo hi x) (a h : ℚ) :
    (finiteInput bits geometry point lo hi).Encloses a h (FiniteFactory.model geometry point x) := by
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  have H : A.Sound := packedArithmetic_sound bits
  have hparameters := H.parameters lo hi x hx a h
  constructor
  · exact hparameters geometry.xiIndex
  · exact hparameters geometry.etaIndex
  · exact H.scalar parameters x a h hparameters geometry.A.re
  · exact H.scalar parameters x a h hparameters point
  · have hm (js : List (Fin geometry.unknownCount)) :
        List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ)))
          (js.map parameters) (js.map x) := by
      induction js with
      | nil => exact .nil
      | cons j js ih => exact .cons (hparameters j) ih
    exact hm (FiniteFactory.roots geometry point)
  · have hm (qs : List ℚ) :
        List.Forall₂ (fun (b : Ball) (r : ℝ) => Ball.Encloses a h b (fun _ => (r : ℂ)))
          (qs.map A.rational) (qs.map (fun q : ℚ => (q : ℝ))) := by
      induction qs with
      | nil => exact .nil
      | cons q qs ih =>
        exact .cons (by simpa only [Complex.ofReal_ratCast] using H.rational a h q) ih
    exact hm (FiniteFactory.poles geometry point)

theorem finiteModel_equivalent {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (q : Scalar B.dimension) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true)
    (hheads : ∀p∈B.geometry.heads,0<p.2) (hc : FiniteFactory.selectionCheck B.geometry q lo hi=true) :
    FiniteFactory.Equivalent (FiniteFactory.model B.geometry q x) (factors (B.family.data x) (q.eval x)) := by
  have hs := FiniteFactory.model_selection B q lo hi x hx hrows ha hheads hc
    (InfinityInput.geometry_poles_perm B.agreement x (B.algebra lo hi x hx hrows ha).admissible hheads)
  constructor
  · exact (B.agreement.xi_value x).symm
  · exact (B.agreement.eta_value x).symm
  · exact (B.agreement.leading_value x).symm
  · rfl
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

/-- Actual finiteData enclosures computed solely from geometry, query and box. -/
theorem finiteBalls_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (q : Scalar B.dimension) (j : ℕ) (c : ℚ)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hc : FiniteFactory.selectionCheck B.geometry q lo hi=true) :
    let bs := finiteBalls bits B.geometry q j c lo hi a h
    let I := finiteData (B.family.data x) (q.eval x) j c
    Ball.Encloses a h bs.1 I.numerator ∧ Ball.Encloses a h bs.2.1 I.denominator ∧
      Ball.Encloses a h bs.2.2 I.radicand := by
  let A := packedArithmetic bits
  have H : A.Sound := packedArithmetic_sound bits
  let p := finiteInput bits B.geometry q lo hi
  let g := FiniteFactory.model B.geometry q x
  let actual := factors (B.family.data x) (q.eval x)
  let K := (canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)
  let t := A.time a h
  have ht : Ball.Encloses a h t (fun s => (s : ℂ)) := H.time a h
  have hp : p.Encloses a h g := finiteInput_encloses bits B.geometry q lo hi x hx a h
  have he := finiteModel_equivalent B q lo hi x hx hrows ha hheads hc
  have hk : Ball.Encloses a h (A.kernelAt B.geometry lo hi (p.path A 4 t))
      (fun s => K.eval (g.path 4 s)) :=
    H.kernelAt B lo hi x a h hx hrows ha hheads (p.path A 4 t) (g.path 4) (hp.path H ht 4)
  have hN := hp.momentNumerator H ht 2 j (c : ℂ) K (H.rational a h c) hk
  have hD := hp.denominator H ht 4
  have hS := hp.radicand H ht 4
  have hn := Arithmetic.encloses_congr hN (fun s => he.momentNumerator 2 j c K s)
  have hd := Arithmetic.encloses_congr hD (fun s => he.denominator 4 s)
  have hs := Arithmetic.encloses_congr hS (fun s => he.radicand 4 s)
  exact ⟨hn,hd,hs⟩

theorem finiteLeafBalls_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (B : BoxFormat D) (leaf : ValueLeaf B.dimension)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hc : finiteLeafCheck B.geometry leaf lo hi=true) :
    let bs := finiteLeafBalls bits B.geometry leaf lo hi a h
    let I := leafData leaf (B.family.data x) x
    Ball.Encloses a h bs.1 I.numerator ∧ Ball.Encloses a h bs.2.1 I.denominator ∧
      Ball.Encloses a h bs.2.2 I.radicand := by
  cases leaf with
  | reW q =>
    simpa only [finiteLeafBalls,leafData,Rat.cast_one] using
      finiteBalls_encloses bits B q 1 1 lo hi x a h hx hrows ha hheads hc
  | imW q =>
    simpa only [finiteLeafBalls,leafData,Rat.cast_one] using
      finiteBalls_encloses bits B q 1 1 lo hi x a h hx hrows ha hheads hc
  | V q =>
    simpa only [finiteLeafBalls,leafData,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      finiteBalls_encloses bits B q 2 (1/2) lo hi x a h hx hrows ha hheads hc
  | rePhaseInf => contradiction
  | imPhaseInf => contradiction
  | L => contradiction

#print axioms finiteLeafBalls_encloses
#print axioms finiteInput_encloses
#print axioms finiteModel_equivalent
#print axioms finiteBalls_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
