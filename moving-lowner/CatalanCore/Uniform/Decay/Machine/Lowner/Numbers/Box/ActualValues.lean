module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Templates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.OldZero

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band Integrals MeasureTheory Set
open CatalanCore.Uniform.Decay.Class

/-- Total semantics for enclosure statements. The unsuccessful algebraic
branch is immaterial: every accepted box proves Admissible. -/
noncomputable def boxPhase (d : Data) : ℂ→ℂ := by
  classical
  exact if h : d.Admissible then Classical.choose (d.exists_phase h) else fun _=>0

 theorem boxPhase_eq {D : ClassDRationalDesign} (a : NumbersAlgebra D) : boxPhase a.data=a.phase := by
  simp only [boxPhase,dite_eq_left a.admissible,NumbersAlgebra.phase]

namespace ValueLeaf
noncomputable def rawValue {n : ℕ} (leaf : ValueLeaf n) (d : Data) (x : Fin n→ℝ) : ℝ :=
  match leaf with
  | .reW q => rawTrace d (d.potential (boxPhase d)) (q.eval x)
  | .imW q => (rawPhase d (d.potential (boxPhase d)) (q.eval x)).im
  | .V q => (boundaryTrace (coverSecond d (boxPhase d)) (rawLift d (q.eval x))).re
  | .rePhaseInf => (∫t in Ioo (0 : ℝ) 1,
      (InfinityFactors.phasePolynomial d 2).eval (t : ℂ)/
        ((InfinityFactors.fromData d).denominator 2 t*(InfinityFactors.fromData d).radical 2 t)).re
  | .imPhaseInf => (∫t in Ioo (0 : ℝ) 1,
      (InfinityFactors.phasePolynomial d 2).eval (t : ℂ)/
        ((InfinityFactors.fromData d).denominator 2 t*(InfinityFactors.fromData d).radical 2 t)).im
  | .L => -(∫t in Ioo (0 : ℝ) 1,
      (InfinityFactors.levelPolynomial d 2).eval (t : ℂ)/
        ((InfinityFactors.fromData d).denominator 2 t*(InfinityFactors.fromData d).radical 2 t)).re

 theorem rawValue_eq_actual {n : ℕ} {D : ClassDRationalDesign} (leaf : ValueLeaf n)
    (a : NumbersAlgebra D) (x : Fin n→ℝ) : leaf.rawValue a.data x=leaf.actualValue a x := by
  cases leaf with
  | reW q => simp only [rawValue,actualValue,boxPhase_eq,NumbersAlgebra.U,NumbersAlgebra.potential]
  | imW q => simp only [rawValue,actualValue,boxPhase_eq,NumbersAlgebra.potential]
  | V q => simp only [rawValue,actualValue,boxPhase_eq,NumbersAlgebra.V]
  | rePhaseInf => rfl
  | imPhaseInf => rfl
  | L => rfl
end ValueLeaf

namespace BoxFormat
variable {D : ClassDRationalDesign} (B : BoxFormat D)
noncomputable def actualValue (x : Fin B.dimension→ℝ) (j : Fin B.values.leaves.length) : ℝ :=
  (B.values.leaves.get j).rawValue (B.family.data x) x
noncomputable def oldValue (x : Fin B.dimension→ℝ) : ℝ :=
  (ValueLeaf.reW B.family.coordinates.oldLeft).rawValue (B.family.data x) x
noncomputable def junctionValue (x : Fin B.dimension→ℝ) : ℝ :=
  (ValueLeaf.reW B.values.J).rawValue (B.family.data x) x

 theorem actualValue_eq (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) (j : Fin B.values.leaves.length) :
    B.actualValue x j=actualValues B.values.leaves (B.algebra lo hi x hx hrows hc) x j := by
  unfold actualValue
  rw [←B.algebra_data lo hi x hx hrows hc,ValueLeaf.rawValue_eq_actual]
  rfl

 theorem oldValue_eq (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) :
    B.oldValue x=(B.algebra lo hi x hx hrows hc).U (B.algebra lo hi x hx hrows hc).old.1 := by
  unfold oldValue
  rw [←B.algebra_data lo hi x hx hrows hc,ValueLeaf.rawValue_eq_actual]
  rfl

 theorem junctionValue_eq (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) :
    B.junctionValue x=(B.algebra lo hi x hx hrows hc).U (B.algebra lo hi x hx hrows hc).J := by
  unfold junctionValue
  rw [←B.algebra_data lo hi x hx hrows hc,ValueLeaf.rawValue_eq_actual]
  change (B.algebra lo hi x hx hrows hc).U (B.values.J.eval x)=_
  rw [←(B.valueFits lo hi x hx hrows hc).junction]

 theorem old_zero_of_junctionValue_zero (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) (hz : B.junctionValue x=0) :
    (B.algebra lo hi x hx hrows hc).U (B.algebra lo hi x hx hrows hc).old.1=0 := by
  apply old_zero_of_junction_zero
  rw [←B.junctionValue_eq lo hi x hx hrows hc]
  exact hz
end BoxFormat
#print axioms ValueLeaf.rawValue_eq_actual
#print axioms BoxFormat.actualValue_eq
#print axioms BoxFormat.old_zero_of_junctionValue_zero
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

