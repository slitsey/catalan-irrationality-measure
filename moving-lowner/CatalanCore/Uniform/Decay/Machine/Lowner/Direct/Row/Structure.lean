module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Templates
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.CoordinateRows
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Types
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Shape
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- The same structural constructor serves every arithmetic arm design. -/
noncomputable def DesignShape.of_arm (F : TranslatedArmDesign) (hc : F.Covers)
    (hl : ArmCarrierLattice F) : DesignShape (armRationalCarrier F hc hl) where
  extension := 2*armModeRankSuffix (armCarrierMode F)
  positive := armCarrierSuffix_pos hc
  blocks := Rows.descriptor_blocks F hc hl

/-- Positive head multiplicities with their total encoded in the data type.
There is no proof argument when a row supplies literal heads. -/
inductive HeadData : ℕ → Type where
  | nil : HeadData 0
  | cons {n : ℕ} (point : ℚ) (multiplicityPred : ℕ) (tail : HeadData n) :
      HeadData (multiplicityPred+1+n)

def HeadData.toList {n : ℕ} : HeadData n → List (ℚ×ℕ)
  | .nil => []
  | .cons q m tail => (q,m+1)::tail.toList

theorem HeadData.total {n : ℕ} (h : HeadData n) : (h.toList.map Prod.snd).sum=n := by
  induction h with
  | nil => rfl
  | cons q m tail ih => simpa only [toList,List.map_cons,List.sum_cons,ih]

structure GeometrySeed where
  oldBand : Bool
  openedProbe : Bool
  selectedRight : Bool
  heads : HeadData (2+(if oldBand then 1 else 0))
  halfOrderPred : ℕ := 1
  rho : ℚ := 0

structure RowFrame (D : ClassDRationalDesign) where
  shape : DesignShape D
  format : BoxFormat D
  program : BoxProgram format

namespace DesignShape
variable {D : ClassDRationalDesign} (s : DesignShape D)
include s

theorem common_checked : commonCheck D=true := by
  have h : ∀ B : BlockGeom,B=altGeom s.extension s.positive → ∀ i : Fin B.common.n,
      (0 : ℚ)≤(B.common.block i).u ∧ (B.common.block i).v≤1 := by
    intro B hB
    subst B
    intro i
    exact ⟨le_refl _,le_refl _⟩
  simpa only [commonCheck,decide_eq_true_eq] using h D.blocks s.blocks

theorem nodes_checked : D.nodeMeasure=CatalanCore.Uniform.Decay.Class.pieceMeasure
    [⟨1,0,1⟩,⟨1/2,1,((1+s.extension : ℚ) : ℝ)⟩] := by
  have hr : D.blocks.rowPieces=[⟨1,0,1⟩,⟨1/2,1,((1+s.extension : ℚ) : ℝ)⟩] := by
    rw [s.blocks]
    unfold BlockGeom.rowPieces
    dsimp only [altGeom,single,commonB,rowB,BlockCollection.pieces,PeriodicBlock.piece]
    norm_num [List.finRange,Rat.cast_add]
  have hc : D.blocks.colPieces=[⟨1,0,1⟩,⟨1/2,1,((1+s.extension : ℚ) : ℝ)⟩] := by
    rw [s.blocks]
    unfold BlockGeom.colPieces
    dsimp only [altGeom,single,commonB,colB,BlockCollection.pieces,PeriodicBlock.piece]
    norm_num [List.finRange,Rat.cast_add]
  rw [ClassDRationalDesign.nodeMeasure,hr,hc,smul_add,←add_smul,
    ←ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem mass_checked : D.blocks.totalMass=1+s.extension/2 := by
  rw [s.blocks]
  norm_num [BlockGeom.totalMass,BlockGeom.gamma,BlockGeom.beta,altGeom,single_mass,
    PeriodicBlock.mass,commonB,rowB]
  <;> ring

def geometryCheck (g : GeometryFormat) : Bool :=
  decide (g.degreeH=0 ∧ g.e=1+s.extension)

/-- A common format constructor generates all fixed coefficient, node and
coordinate matches. The only guard is finite data well-formedness. -/
def makeFormat (g : GeometryFormat) (extra : List (ValueLeaf g.unknownCount))
    (hc : s.geometryCheck g=true) : BoxFormat D := by
  have h : g.degreeH=0 ∧ g.e=1+s.extension := of_decide_eq_true hc
  exact BoxFormat.ofGeometry D g h.1 (by rw [h.2]; exact s.nodes_checked) extra

/-- Literal geometry data, preserving grouped heads and their multiplication
order. The endpoint and both structural proofs are generated once. -/
def geometry (seed : GeometrySeed) : GeometryFormat where
  heads := seed.heads.toList
  e := 1+s.extension
  oldBand := seed.oldBand
  openedProbe := seed.openedProbe
  selectedRight := seed.selectedRight
  halfOrder := seed.halfOrderPred+1
  halfOrder_pos := Nat.succ_pos _
  rho := seed.rho
  enough := by rw [seed.heads.total]; omega

theorem geometry_degreeH (seed : GeometrySeed) : (s.geometry seed).degreeH=0 := by
  cases hb : seed.oldBand <;>
  simp only [GeometryFormat.degreeH,GeometryFormat.degreeN,GeometryFormat.bandBit,geometry,HeadData.total]
  all_goals simp only [hb,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The emitter's proof-free common constructor: literal seed, sparse extra
leaves, trace data and phase data produce shape, BoxFormat and BoxProgram. -/
def makeFrame (seed : GeometrySeed)
    (extra : List (ValueLeaf (s.geometry seed).unknownCount))
    (trace : Signs.TraceTable (s.geometry seed).unknownCount)
    (phase : Phase.Table (s.geometry seed).unknownCount) : RowFrame D := by
  have hc : s.geometryCheck (s.geometry seed)=true := by
    simp only [geometryCheck,decide_eq_true_eq]
    exact ⟨s.geometry_degreeH seed,rfl⟩
  let B := s.makeFormat (s.geometry seed) extra hc
  exact ⟨s,B,⟨trace,phase⟩⟩

/-- Existing-layout constructor used by every emitted row. The two equality
witnesses are intrinsic selector identities, supplied by reflexivity as data;
no row theorem, reindexing, or endpoint reconstruction is involved. -/
def makeFrameWithLayout (seed : GeometrySeed)
    (values : ValueLayout (s.geometry seed).unknownCount)
    (hJ : values.J=(geometryCoordinates (s.geometry seed)).junctionExpression)
    (hP : values.probeLeft=(geometryCoordinates (s.geometry seed)).probeLeft)
    (trace : Signs.TraceTable (s.geometry seed).unknownCount)
    (phase : Phase.Table (s.geometry seed).unknownCount) : RowFrame D := by
  let core := s.makeFrame seed [] trace phase
  let B : BoxFormat D :=
    { core.format with values := values,junction := hJ,probe := hP }
  exact ⟨s,B,⟨trace,phase⟩⟩
end DesignShape

def RowFrame.toRowData {D : ClassDRationalDesign} {P I : Type} (f : RowFrame D)
    (lo hi : Fin f.format.dimension → ℚ) (rho loss rate : ℚ)
    (intervals : Fin f.format.values.leaves.length → RatInterval)
    (period : P) (integrals : Fin f.format.values.leaves.length → I)
    (endpoint : EndpointCode D f.format.values.leaves f.format.values.J)
    (kernelCache : KernelCache := ⟨0,[]⟩) : RowData P I :=
  ⟨D,f.shape,f.format,f.program,lo,hi,rho,loss,rate,intervals,period,integrals,endpoint,kernelCache⟩

namespace RowData
variable {P I : Type} (r : RowData P I)

theorem blocks_checked : r.design.blocks=
    altGeom r.shape.extension r.shape.positive := r.shape.blocks

theorem common_checked : commonCheck r.design=true := r.shape.common_checked

theorem nodes_checked : r.design.nodeMeasure=CatalanCore.Uniform.Decay.Class.pieceMeasure
    [⟨1,0,1⟩,⟨1/2,1,(r.format.family.endpoint : ℝ)⟩] := r.format.nodes

theorem format_matches : GeometryMatches r.format.geometry r.format.family := r.format.agreement

structure FiniteReceipts (pi : RatInterval) : Prop where
  algebra : r.format.algebraCheck r.lo r.hi=true
  trace : r.program.trace.check r.format.family r.lo r.hi=true
  phase : r.program.phase.check r.format.family r.lo r.hi=true
  values : r.format.values.check r.rho r.loss r.lo r.hi r.intervals pi=true

theorem combined_checked (pi : RatInterval)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals pi=true) :
    r.FiniteReceipts pi := by
  have h := r.program.components r.rho r.loss r.lo r.hi r.intervals pi hc
  have hb := r.format.baseCheck_components r.program.trace r.rho r.loss r.lo r.hi r.intervals pi h.1
  exact ⟨hb.1,hb.2.1,h.2,hb.2.2⟩

theorem algebra_checked (pi : RatInterval)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals pi=true) :
    r.format.algebraCheck r.lo r.hi=true := (r.combined_checked pi hc).algebra

theorem trace_checked (pi : RatInterval)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals pi=true) :
    r.program.trace.check r.format.family r.lo r.hi=true := (r.combined_checked pi hc).trace

theorem coordinates_checked (pi : RatInterval)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals pi=true) :
    r.format.family.coordinates.check r.lo r.hi=true := by
  have h := (r.format.algebraCheck_components r.lo r.hi (r.algebra_checked pi hc)).2.2
  have hh : (r.format.family.coordinates.check r.lo r.hi=true ∧
      r.format.family.degreeCheck=true) ∧
      checkAll r.format.family.basicGuards r.lo r.hi (fun i => Fin.elim0 i)=true := by
    simpa only [AlgebraicFamily.algebraCheck,Bool.and_eq_true] using h
  exact hh.1.1

theorem coordinate_facts (pi : RatInterval)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals pi=true)
    (x : Fin r.format.dimension → ℝ) (hx : InBox r.lo r.hi x) :
    r.format.family.coordinates.Facts x :=
  r.format.family.coordinates.check_sound r.lo r.hi hx (r.coordinates_checked pi hc)

noncomputable def restore {k : ℕ} (coordinates : Fin r.format.dimension → Scalar k)
    (u : Fin k → ℝ) : Fin r.format.dimension → ℝ := fun j => (coordinates j).eval u

def coordinateBoxCheck {k : ℕ} (coordinates : Fin r.format.dimension → Scalar k)
    (lo hi : Fin k → ℚ) : Bool :=
  decide (∀ j,r.lo j≤((coordinates j).enclosure lo hi).value.lo ∧
    ((coordinates j).enclosure lo hi).value.hi≤r.hi j)

theorem coordinate_box {k : ℕ} (coordinates : Fin r.format.dimension → Scalar k)
    (lo hi : Fin k → ℚ) {u : Fin k → ℝ} (hu : InBox lo hi u)
    (hc : r.coordinateBoxCheck coordinates lo hi=true) :
    InBox r.lo r.hi (r.restore coordinates u) := by
  have h : ∀ j,r.lo j≤((coordinates j).enclosure lo hi).value.lo ∧
      ((coordinates j).enclosure lo hi).value.hi≤r.hi j := of_decide_eq_true hc
  intro j
  have he := ((coordinates j).enclosure_contains lo hi hu).1
  exact ⟨(Rat.cast_le.mpr (h j).1).trans he.1,he.2.trans (Rat.cast_le.mpr (h j).2)⟩

def characteristicSystem {k : ℕ} (coordinates : Fin r.format.dimension → Scalar k) :
    Fin r.format.geometry.characteristicRows.length → Scalar k := fun i =>
  SolveAux.Period.substitute coordinates (r.format.geometry.characteristicRows.getD i.val (.const 0))

theorem characteristic_of_generated_equations {k : ℕ}
    (coordinates : Fin r.format.dimension → Scalar k) (u : Fin k → ℝ)
    (hz : ∀ i,(r.characteristicSystem coordinates i).eval u=0) :
    ∀ e∈r.format.geometry.characteristicRows,e.eval (r.restore coordinates u)=0 :=
  SolveAux.Period.original_rows_zero r.format.geometry.characteristicRows coordinates rfl u hz
end RowData

#print axioms DesignShape.of_arm
#print axioms DesignShape.common_checked
#print axioms DesignShape.nodes_checked
#print axioms DesignShape.mass_checked
#print axioms DesignShape.makeFormat
#print axioms DesignShape.geometry_degreeH
#print axioms DesignShape.makeFrame
#print axioms DesignShape.makeFrameWithLayout
#print axioms RowData.combined_checked
#print axioms RowData.coordinates_checked
#print axioms RowData.coordinate_box
#print axioms RowData.characteristic_of_generated_equations
end CatalanCore.Uniform.Decay.Machine.Direct
