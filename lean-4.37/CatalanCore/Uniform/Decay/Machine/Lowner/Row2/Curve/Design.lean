module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Design
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Row2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Moving
public import CatalanCore.Uniform.Decay.Machine.Lowner.KeptSimple
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
open Set MeasureTheory
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Uniform.Content.Shape

 theorem design_nodes (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    (Root.design s hs).nodeMeasure = pieceMeasure Energy.row2NodePieces := by
  have hr : (Root.design s hs).blocks.rowPieces = Energy.row2NodePieces := by
    rw [Root.design_blocks]
    unfold BlockGeom.rowPieces
    dsimp only [altGeom,single,commonB,rowB,BlockCollection.pieces,PeriodicBlock.piece]
    norm_num [List.finRange,Energy.row2NodePieces,Numbers.e,Numbers.c]
  have hc : (Root.design s hs).blocks.colPieces = Energy.row2NodePieces := by
    rw [Root.design_blocks]
    unfold BlockGeom.colPieces
    dsimp only [altGeom,single,commonB,colB,BlockCollection.pieces,PeriodicBlock.piece]
    norm_num [List.finRange,Energy.row2NodePieces,Numbers.e,Numbers.c]
  rw [ClassDRationalDesign.nodeMeasure,hr,hc,smul_add,← add_smul,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem common_interval (s : ℚ) (hs : s=1/3 ∨ s=2/3)
    (j : Fin (Root.design s hs).blocks.common.n) :
    ((Root.design s hs).blocks.common.block j).u = 0 ∧
      ((Root.design s hs).blocks.common.block j).v = 1 := by
  have h : ∀ B : BlockGeom, B=altGeom (52/255) (by norm_num) →
      ∀ j : Fin B.common.n, (B.common.block j).u=0 ∧ (B.common.block j).v=1 := by
    intro B he
    subst B
    intro j
    exact ⟨rfl,rfl⟩
  exact h _ (Root.design_blocks s hs) j

/-- The helper multiplicity is the pole order; simple poles contribute once. -/
theorem helperDeficit_order_one (D : ClassDRationalDesign)
    (ho : ∀ j, (D.pole j).order=1)
    (hh : Function.Injective (fun j => (D.pole j).headRate)) (G : ℝ → ℝ) (J : ℝ) :
    helperDeficit D G J = ∑ j : Fin D.poleCount,
      ∫ t in min J (-((D.pole j).headRate:ℝ))..max J (-((D.pole j).headRate:ℝ)), max (-G t) 0 := by
  let f (j : Fin D.poleCount) : ℝ :=
    ∫ t in min J (-((D.pole j).headRate:ℝ))..max J (-((D.pole j).headRate:ℝ)), max (-G t) 0
  change (∑ h : Fin (Fintype.card (Helper D)), f (((Fintype.equivFin (Helper D)).symm h).1)) = ∑ j, f j
  rw [(Fintype.equivFin (Helper D)).symm.sum_comp (fun h : Helper D => f h.1)]
  exact sum_keptHelpers_order_one D ho hh f

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Curve
