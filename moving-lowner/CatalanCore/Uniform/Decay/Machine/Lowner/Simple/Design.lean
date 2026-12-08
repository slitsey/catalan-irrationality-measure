module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Value
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes
public import CatalanCore.Uniform.Content.Shape.Alt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Uniform.Content.Shape MeasureTheory

noncomputable def nodePieces (p : Parameters) : List Piece := [⟨1,0,1⟩,⟨1/2,1,p.e⟩]
noncomputable def sigmaPieces (p : Parameters) (j : ℝ) : List Piece := [⟨2,j,-(p.g:ℝ)⟩,⟨1,-(p.g:ℝ),0⟩]

/-- The arithmetic offset and stride do not enter the common continuous problem. -/
structure DesignData (p : Parameters) (D : ClassDRationalDesign) : Prop where
  blocks : D.blocks = altGeom (2*p.c) (mul_pos (by norm_num) p.c_pos)
  poleCount : D.poleCount=2
  order : ∀ i, (D.pole i).order=1
  head : ∀ i, (D.pole i).headRate=if i.val=0 then 0 else p.g

namespace DesignData
 theorem mass {p : Parameters} {D : ClassDRationalDesign} (h : DesignData p D) :
    D.blocks.totalMass=p.a := by
  rw [h.blocks]
  norm_num [BlockGeom.totalMass,BlockGeom.gamma,BlockGeom.beta,altGeom,single_mass,
    PeriodicBlock.mass,commonB,rowB,Parameters.a]
  <;> ring

 theorem nodes {p : Parameters} {D : ClassDRationalDesign} (h : DesignData p D) :
    D.nodeMeasure=pieceMeasure (nodePieces p) := by
  have hrow : D.blocks.rowPieces=nodePieces p := by
    rw [h.blocks]
    unfold BlockGeom.rowPieces
    dsimp only [altGeom,single,commonB,rowB,BlockCollection.pieces,PeriodicBlock.piece]
    norm_num [List.finRange,nodePieces,Parameters.e]
  have hcol : D.blocks.colPieces=nodePieces p := by
    rw [h.blocks]
    unfold BlockGeom.colPieces
    dsimp only [altGeom,single,commonB,colB,BlockCollection.pieces,PeriodicBlock.piece]
    norm_num [List.finRange,nodePieces,Parameters.e]
  rw [ClassDRationalDesign.nodeMeasure,hrow,hcol,smul_add,←add_smul,
    ←ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

 theorem common_interval {p : Parameters} {D : ClassDRationalDesign} (h : DesignData p D)
    (i : Fin D.blocks.common.n) : (D.blocks.common.block i).u=0 ∧ (D.blocks.common.block i).v=1 := by
  have hh : ∀ B : BlockGeom, B=altGeom (2*p.c) (mul_pos (by norm_num) p.c_pos) →
      ∀ i : Fin B.common.n, (B.common.block i).u=0 ∧ (B.common.block i).v=1 := by
    intro B he
    subst B
    intro i
    exact ⟨rfl,rfl⟩
  exact hh D.blocks h.blocks i
end DesignData
#print axioms DesignData.nodes
#print axioms DesignData.mass
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
