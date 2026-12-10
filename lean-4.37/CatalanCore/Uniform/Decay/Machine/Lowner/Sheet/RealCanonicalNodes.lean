module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealAxisDensity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.DensityCoefficients

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex MeasureTheory
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

noncomputable def realNodePieces (e : ℝ) : List Piece := [⟨1,0,1⟩,⟨1/2,1,e⟩]
noncomputable def realNodeMeasure (e : ℝ) : Measure ℂ := pieceMeasure (realNodePieces e)

 theorem nodeDensity_nonneg (e x : ℝ) : 0 ≤ Band.nodeDensity e x := by
  unfold Band.nodeDensity
  split_ifs <;> norm_num

 theorem nodeDensity_ne_zero_cases {e x : ℝ} (h : Band.nodeDensity e x ≠ 0) :
    x∈Ioo (0 : ℝ) 1 ∨ x∈Ioo (1 : ℝ) e := by
  by_cases h0 : 0 < x ∧ x < 1
  · exact Or.inl h0
  by_cases h1 : 1 < x ∧ x < e
  · exact Or.inr h1
  exact False.elim (h (by simp [Band.nodeDensity,h0,h1]))

 theorem nodeDensity_eq_pieces (e x : ℝ) :
    piecesDensity (realNodePieces e) x=Real.toNNReal (Band.nodeDensity e x) := by
  classical
  by_cases h0 : 0 < x ∧ x < 1
  · have h1 : ¬(1 < x ∧ x < e) := by rintro ⟨hx,_⟩; linarith [h0.2]
    simp [piecesDensity,realNodePieces,mem_Ioo,h0,h1,Band.nodeDensity]
  · by_cases h1 : 1 < x ∧ x < e
    · simp [piecesDensity,realNodePieces,mem_Ioo,h0,h1,Band.nodeDensity]
    · simp [piecesDensity,realNodePieces,mem_Ioo,h0,h1,Band.nodeDensity]

 theorem realNodeMeasure_eq_axis (e : ℝ) :
    realNodeMeasure e=axisMeasure (fun x => Real.toNNReal (Band.nodeDensity e x)) := by
  rw [realNodeMeasure,pieceMeasure_eq_axis]
  congr 1
  exact funext (nodeDensity_eq_pieces e)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realNodeMeasure_eq_axis
