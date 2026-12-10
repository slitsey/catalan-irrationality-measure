module

public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Convex
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Assembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open MeasureTheory
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy

/-- Fixed-mass energy convexity for arbitrary nonnegative bounded interval
densities; the densities may differ on overlapping supports. -/
theorem pieces_average_energy_le (A B : List Piece)
    (hA : ∀ p ∈ A, 0 ≤ p.w ∧ p.lo ≤ p.hi)
    (hB : ∀ p ∈ B, 0 ≤ p.w ∧ p.lo ≤ p.hi) (hm : pmass A = pmass B) :
    -energyC (ENNReal.ofReal (1/2 : ℝ) • (pieceMeasure A+pieceMeasure B)) ≤ nodeEnergy A B := by
  obtain ⟨a,C,ha⟩ := SolvesAux.list_piece_ball A (fun p hp => (hA p hp).1)
  obtain ⟨b,C',hb⟩ := SolvesAux.list_piece_ball B (fun p hp => (hB p hp).1)
  letI := SolvesAux.finite_of_ball ha
  letI := SolvesAux.finite_of_ball hb
  have hmass : (pieceMeasure A).real Set.univ = (pieceMeasure B).real Set.univ := by
    rw [SolvesAux.list_piece_mass _ hA,SolvesAux.list_piece_mass _ hB,hm]
  have h := average_energy_le (pieceMeasure A) (pieceMeasure B)
    (tame_ball ha (le_max_left a b)) (tame_ball hb (le_max_right a b)) hmass
  rw [Energy.energyC_pieceMeasure A hA,Energy.energyC_pieceMeasure B hB] at h
  simpa only [neg_neg,sub_neg_eq_add,nodeEnergy] using h

/-- The actual frozen charge is minus the average of the row and column
node densities. Its energy never exceeds their separate-energy normalizer. -/
theorem frozen_energy_le_nodeEnergy (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    (frozen D).energy pt ≤ D.blocks.nodeEnergy := by
  have hv (ps : List Piece) (h : ps = D.blocks.rowPieces ∨ ps = D.blocks.colPieces) :
      ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    rcases h with rfl | rfl <;> intro p hp <;> rcases List.mem_append.mp hp with hp | hp
    · exact SolvesAux.collection_valid _ p hp
    · exact SolvesAux.collection_valid _ p hp
    · exact SolvesAux.collection_valid _ p hp
    · exact SolvesAux.collection_valid _ p hp
  rw [Energy.frozen_energy _ _ (Energy.frozen_valid D pt),Energy.frozenCarrier_eq_node]
  exact pieces_average_energy_le _ _ (hv _ (Or.inl rfl)) (hv _ (Or.inr rfl))
    (D.blocks.pmass_rowPieces.trans D.blocks.pmass_colPieces.symm)

#print axioms pieces_average_energy_le
#print axioms frozen_energy_le_nodeEnergy
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
