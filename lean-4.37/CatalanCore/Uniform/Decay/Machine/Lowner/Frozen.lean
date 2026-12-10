module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP
public import CatalanCore.Uniform.Decay.Machine.Lowner.Presentation
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open scoped BigOperators

/-- The signed stored density has exactly its interval logarithmic potential. -/
theorem frozenBlocks_potential (B : BlockCollection) (w : ℚ) (pt : ℕ → ℝ) (z : ℂ) :
    (frozenBlocks B w).potential pt z = (w : ℝ) * ppotC B.pieces z := by
  have hp : ppotC B.pieces z = ∑ j : Fin B.n,
      (1 / ((B.block j).d : ℝ)) * ∫ t in ((B.block j).u : ℝ)..((B.block j).v : ℝ), -Real.log ‖z - (t : ℂ)‖ := by
    unfold ppotC BlockCollection.pieces
    rw [List.map_map, ← Fin.sum_univ_def]
    rfl
  simp only [PiecewiseMeasure.potential, frozenBlocks, List.map_ofFn, List.sum_ofFn,
    Endpoint.val, Rat.cast_div, Rat.cast_natCast]
  rw [hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  push_cast
  ring

/-- The EP's frozen potential is the physical average-node potential, with the required sign. -/
theorem frozen_potential (D : ClassDRationalDesign) (pt : ℕ → ℝ) (z : ℂ) :
    (frozen D).potential pt z = potC D.nodeMeasure z := by
  change (frozenBlocks D.blocks.common (-1) ++ frozenBlocks D.blocks.row (-1 / 2) ++
    frozenBlocks D.blocks.column (-1 / 2)).potential pt z = _
  have hadd (A B : PiecewiseMeasure) : (A ++ B).potential pt z = A.potential pt z + B.potential pt z := by
    simp [PiecewiseMeasure.potential]
  rw [hadd, hadd, frozenBlocks_potential, frozenBlocks_potential, frozenBlocks_potential,
    D.potC_nodeMeasure]
  unfold BlockGeom.nodePot BlockGeom.rowPieces BlockGeom.colPieces ppotC
  simp only [List.map_append, List.sum_append]
  push_cast
  ring

end CatalanCore.Uniform.Decay.Machine.Lowner

