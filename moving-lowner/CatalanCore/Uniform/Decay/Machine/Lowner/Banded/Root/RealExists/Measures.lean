module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists.Intervals
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Complex Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open LownerSheet
private theorem pieceMeasure_sum (ps : List Piece) : (ps.map intervalPieceMeasure).sum=pieceMeasure ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa only [List.map_cons,List.sum_cons,pieceMeasure] using congrArg (intervalPieceMeasure p+·) ih
private theorem bandsMeasure_sum (phase : ℝ → ℝ) (bs : List Energy.BandBlock) :
    (bs.map (bandMeasure phase)).sum=bandsMeasure phase bs := by
  induction bs with
  | nil => rfl
  | cons B bs ih => simpa only [List.map_cons,List.sum_cons,bandsMeasure] using congrArg (bandMeasure phase B+·) ih
 theorem intervalTotal_sum {D : ClassDRationalDesign} (n : Numbers D) :
    (∑ iv : numbersIntervalSet n,intervalTotal n iv.val)=numbersRealTotal n := by
  classical
  rw [numbersInterval_sum]
  have hg : (n.gapPairs.map (intervalTotal n)).sum=pieceMeasure n.gaps := by
    have he : n.gapPairs.map (intervalTotal n)=n.gaps.map intervalPieceMeasure := by
      rw [Numbers.gaps,List.map_map]
      apply List.map_congr_left
      intro iv hi
      simp [intervalTotal,hi]
    rw [he,pieceMeasure_sum]
  have hb : (n.intervals.map (intervalTotal n)).sum=bandsMeasure n.physicalPhase n.bands := by
    have he : n.intervals.map (intervalTotal n)=n.bands.map (bandMeasure n.physicalPhase) := by
      rw [Numbers.bands,List.map_map]
      apply List.map_congr_left
      intro iv hi
      simp [intervalTotal,interval_not_gap n hi,numbersBandBlock]
    rw [he,bandsMeasure_sum]
  rw [hg,hb]
  rfl
 theorem intervalNodes_sum {D : ClassDRationalDesign} (n : Numbers D) :
    (∑ iv : numbersIntervalSet n,intervalNodes n iv)=D.nodeMeasure+D.nodeMeasure :=
  intervalNode_measure_partition n
 theorem intervalTotal_finite {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    IsFiniteMeasure (intervalTotal n iv.val) := by
  classical
  unfold intervalTotal
  split_ifs with hi
  · apply SolvesAux.finite_of_ball (SolvesAux.interval_piece_ball _ ?_)
    exact add_nonneg (n.density_nonnegative _) (Numbers.nodeDensity_nonnegative _ _)
  · have hb := (numbersInterval_mem n).mp iv.property |>.resolve_left hi
    obtain ⟨b,A,hB⟩ := coverBand_ball (numbersBandBlock n iv.val)
      (n.bands_valid _ (numbersBandBlock_mem n hb)).2.1
    exact SolvesAux.finite_of_ball hB
 theorem intervalNodes_finite {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    IsFiniteMeasure (intervalNodes n iv) := by
  apply SolvesAux.finite_of_ball (SolvesAux.interval_piece_ball _ ?_)
  exact mul_nonneg (by norm_num) (nodeDensity_nonneg _ _)
 theorem intervalTotal_carrier {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    ∀ᵐ z ∂intervalTotal n iv.val,z∈Complex.ofReal '' Icc iv.val.1 iv.val.2 := by
  classical
  unfold intervalTotal
  split_ifs
  · rw [intervalPiece_eq_realDensityMeasure]
    exact realDensityMeasure_carrier _ _ _
  · exact realDensityMeasure_carrier _ _ _
 theorem intervalNodes_carrier {D : ClassDRationalDesign} (n : Numbers D) (iv : numbersIntervalSet n) :
    ∀ᵐ z ∂intervalNodes n iv,z∈Complex.ofReal '' Icc iv.val.1 iv.val.2 := by
  rw [intervalNodes,intervalPiece_eq_realDensityMeasure]
  exact realDensityMeasure_carrier _ _ _
#print axioms intervalTotal_sum
#print axioms intervalNodes_sum
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
