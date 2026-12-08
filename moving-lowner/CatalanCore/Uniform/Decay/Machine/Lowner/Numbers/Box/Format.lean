module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryCharacteristic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Fields

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

def CoordinateLayout.junctionExpression {n : ℕ} (c : CoordinateLayout n) : Scalar n :=
  if c.selectedRight then c.oldR else c.oldLeft
 theorem CoordinateLayout.junctionExpression_value {n : ℕ} (c : CoordinateLayout n) (x : Fin n→ℝ) :
    c.junctionExpression.eval x=c.J x := by
  unfold junctionExpression CoordinateLayout.J CoordinateLayout.old
  split_ifs <;> rfl

/-- Fixed design, coefficient expressions and finite value-query vocabulary.
Every geometric matching field is a syntactic coefficient/index identity.
No solution, sign, phase, integral or Numbers datum is stored here. -/
structure BoxFormat (D : ClassDRationalDesign) where
  geometry : GeometryFormat
  family : AlgebraicFamily geometry.unknownCount
  agreement : GeometryMatches geometry family
  nodes : D.nodeMeasure=CatalanCore.Uniform.Decay.Class.pieceMeasure [⟨1,0,1⟩,⟨1/2,1,(family.endpoint : ℝ)⟩]
  closedContact : family.coordinates.openedProbe=false → family.coordinates.probeLeft∈family.hRoots
  values : ValueLayout geometry.unknownCount
  junction : values.J=family.coordinates.junctionExpression
  probe : values.probeLeft=family.coordinates.probeLeft

namespace BoxFormat
variable {D : ClassDRationalDesign} (B : BoxFormat D)
abbrev dimension := B.geometry.unknownCount

def algebraCheck (lo hi : Fin B.dimension→ℚ) : Bool :=
  B.geometry.topMatch && commonCheck D && B.family.algebraCheck lo hi

 theorem algebraCheck_components (lo hi : Fin B.dimension→ℚ) (hc : B.algebraCheck lo hi=true) :
    B.geometry.topMatch=true ∧ commonCheck D=true ∧ B.family.algebraCheck lo hi=true := by
  simpa only [algebraCheck,Bool.and_eq_true,and_assoc] using hc

noncomputable def algebra (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) : NumbersAlgebra D := by
  have h := B.algebraCheck_components lo hi hc
  exact B.family.algebra_of_solution D lo hi x hx
    (B.agreement.characteristic x hrows h.1) B.nodes B.closedContact h.2.1 h.2.2

 theorem algebra_data (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) : (B.algebra lo hi x hx hrows hc).data=B.family.data x := rfl

 theorem valueFits (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hc : B.algebraCheck lo hi=true) : B.values.Fits (B.algebra lo hi x hx hrows hc) x := by
  constructor
  · rw [B.junction]
    exact (CoordinateLayout.junctionExpression_value B.family.coordinates x).symm
  · rw [B.probe]
    rfl
end BoxFormat
#print axioms BoxFormat.algebra
#print axioms BoxFormat.valueFits
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box



