module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.GeometryMatch
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Format

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux

/-- Coordinate indices are defined once for all four discrete formats. -/
def geometryOldLeft (g : GeometryFormat) : Fin g.unknownCount :=
  g.oldIndex ⟨0,by unfold GeometryFormat.oldCount; split <;> omega⟩
def geometryOldRight (g : GeometryFormat) : Fin g.unknownCount :=
  g.oldIndex ⟨if g.oldBand then 1 else 0,by unfold GeometryFormat.oldCount; split <;> omega⟩
def geometryProbeRight (g : GeometryFormat) : Fin g.unknownCount :=
  g.probeIndex ⟨if g.openedProbe then 1 else 0,by
    unfold GeometryFormat.probeCount GeometryFormat.probeBit; split <;> omega⟩

def geometryCoordinates (g : GeometryFormat) : CoordinateLayout g.unknownCount where
  oldBand := g.oldBand
  openedProbe := g.openedProbe
  selectedRight := g.selectedRight
  oldLeft := .param (geometryOldLeft g)
  oldRight := .param (geometryOldRight g)
  probeLeft := .param g.firstProbe
  probeRight := .param (geometryProbeRight g)

/-- The requested formats have no unlisted H roots: an opened probe has H=1,
and a closed probe contributes the one already named contact factor. -/
def geometryFamily (g : GeometryFormat) : AlgebraicFamily g.unknownCount where
  coordinates := geometryCoordinates g
  xi := .param g.xiIndex
  eta := .param g.etaIndex
  leading := g.A.re
  endpoint := g.e
  heads := g.heads
  numerator := g.N.map ComplexScalar.re
  hRoots := if g.openedProbe then [] else [.param g.firstProbe]

 theorem geometryFamily_contact (g : GeometryFormat) :
    (geometryFamily g).coordinates.openedProbe=false →
      (geometryFamily g).coordinates.probeLeft∈(geometryFamily g).hRoots := by
  intro h
  change g.openedProbe=false at h
  simp [geometryFamily,geometryCoordinates,h]

 theorem geometryCoordinates_J (g : GeometryFormat) (x : Fin g.unknownCount→ℝ) :
    (geometryCoordinates g).J x=x g.selectedOld := by
  cases hb : g.oldBand <;> cases hs : g.selectedRight <;>
    simp [geometryCoordinates,CoordinateLayout.J,CoordinateLayout.old,CoordinateLayout.oldR,
      geometryOldLeft,geometryOldRight,GeometryFormat.selectedOld,hb,hs,Scalar.eval,Expr.value]

 theorem geometryCoordinates_junctionExpression (g : GeometryFormat) :
    (geometryCoordinates g).junctionExpression=Expr.param g.selectedOld := by
  cases hb : g.oldBand <;> cases hs : g.selectedRight <;>
    simp [CoordinateLayout.junctionExpression,geometryCoordinates,CoordinateLayout.oldR,
      geometryOldLeft,geometryOldRight,GeometryFormat.selectedOld,hb,hs]
 theorem map_finRange_two {α : Type} (n : ℕ) (hn : n=2) (f : Fin n→α) :
    (List.finRange n).map f=[f ⟨0,by omega⟩,f ⟨1,by omega⟩] := by
  subst n
  simp [List.finRange_succ]

 theorem geometryCoordinates_branches (g : GeometryFormat) :
    (geometryCoordinates g).rootExpressions=g.branchIndices.map Expr.param := by
  have ho : g.oldBand=true → (List.finRange g.oldCount).map g.oldIndex=[geometryOldLeft g,geometryOldRight g] := by
    intro hb
    rw [map_finRange_two g.oldCount (by simp [GeometryFormat.oldCount,hb])]
    simp [geometryOldLeft,geometryOldRight,hb]
  have hprobe : g.openedProbe=true → (List.finRange g.probeCount).map g.probeIndex=[g.firstProbe,geometryProbeRight g] := by
    intro hp
    rw [map_finRange_two g.probeCount (by simp [GeometryFormat.probeCount,GeometryFormat.probeBit,hp])]
    simp [GeometryFormat.firstProbe,geometryProbeRight,hp]
  by_cases hb : g.oldBand=true <;> by_cases hp : g.openedProbe=true <;>
    simp [geometryCoordinates,CoordinateLayout.rootExpressions,GeometryFormat.branchIndices,hb,hp,ho,hprobe]
 theorem geometryFamily_H (g : GeometryFormat) (hH : g.degreeH=0) :
    branchExpressions (geometryFamily g).hRoots=g.H := by
  unfold GeometryFormat.H
  have he : (List.ofFn (fun j : Fin g.degreeH=>ComplexScalar.parameter (g.hIndex j)))=[] := by
    apply List.eq_nil_iff_length_eq_zero.mpr
    simpa only [List.length_ofFn] using hH
  rw [he]
  cases hp : g.openedProbe <;>
    simp [geometryFamily,branchExpressions,geometryCoordinates,hp,realScalar,ComplexScalar.parameter]

 theorem geometryFamily_matches (g : GeometryFormat) (hH : g.degreeH=0) :
    GeometryMatches g (geometryFamily g) where
  xi := rfl
  eta := rfl
  leading := rfl
  endpoint := rfl
  heads := rfl
  numerator := rfl
  hFactors := geometryFamily_H g hH
  branchCoordinates := geometryCoordinates_branches g

#print axioms geometryCoordinates_J
#print axioms geometryCoordinates_branches
#print axioms geometryFamily_matches
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box


