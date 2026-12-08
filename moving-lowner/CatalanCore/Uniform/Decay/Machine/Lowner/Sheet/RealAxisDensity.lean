module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealVariableMeasure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open scoped NNReal ENNReal

noncomputable def axisMeasure (f : ℝ → ℝ≥0) : Measure ℂ :=
  (volume.withDensity (fun x => (f x : ℝ≥0∞))).map Complex.ofReal

 theorem axisMeasure_mono {f g : ℝ → ℝ≥0} (h : f ≤ᵐ[volume] g) : axisMeasure f ≤ axisMeasure g := by
  apply Measure.map_mono ?_ Complex.continuous_ofReal.measurable
  apply withDensity_mono
  exact h.mono (fun x hx => by
    change (f x : ℝ≥0∞) ≤ (g x : ℝ≥0∞)
    exact_mod_cast hx)

 theorem axisMeasure_add {f g : ℝ → ℝ≥0} (hf : Measurable f) :
    axisMeasure (fun x => f x+g x) = axisMeasure f+axisMeasure g := by
  unfold axisMeasure
  have he : (fun x => ((f x+g x : ℝ≥0) : ℝ≥0∞)) =
      (fun x => (f x : ℝ≥0∞))+(fun x => (g x : ℝ≥0∞)) := by funext x; simp
  rw [he,withDensity_add_left hf.coe_nnreal_ennreal,Measure.map_add _ _ Complex.continuous_ofReal.measurable]

 theorem axisMeasure_indicator (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ≥0) :
    axisMeasure (s.indicator f) = ((volume.restrict s).withDensity (fun x => (f x : ℝ≥0∞))).map Complex.ofReal := by
  unfold axisMeasure
  have he : (fun x => ((s.indicator f x : ℝ≥0) : ℝ≥0∞)) = s.indicator (fun x => (f x : ℝ≥0∞)) := by
    funext x
    by_cases hx : x∈s <;> simp [hx]
  rw [he,withDensity_indicator hs]

 theorem realDensityMeasure_eq_axis (f : ℝ → ℝ≥0) (a b : ℝ) :
    realDensityMeasure f a b = axisMeasure ((Ioo a b).indicator f) := by
  rw [axisMeasure_indicator _ measurableSet_Ioo,restrict_Ioo_eq_restrict_Ioc]
  rfl

noncomputable def piecesDensity (ps : List Piece) (x : ℝ) : ℝ≥0 :=
  (ps.map fun p => (Ioo p.lo p.hi).indicator (fun _ => Real.toNNReal p.w) x).sum

 theorem piecesDensity_measurable (ps : List Piece) : Measurable (piecesDensity ps) := by
  induction ps with
  | nil => exact measurable_const
  | cons p ps ih =>
    exact (measurable_const.indicator measurableSet_Ioo).add ih

 theorem pieceMeasure_eq_axis (ps : List Piece) : pieceMeasure ps = axisMeasure (piecesDensity ps) := by
  induction ps with
  | nil => simp [pieceMeasure,axisMeasure,piecesDensity]
  | cons p ps ih =>
    rw [pieceMeasure,ih,intervalPiece_eq_realDensityMeasure,realDensityMeasure_eq_axis]
    exact (axisMeasure_add (measurable_const.indicator measurableSet_Ioo)).symm

noncomputable def bandsDensity (phase : ℝ → ℝ) (bs : List Energy.BandBlock) (x : ℝ) : ℝ≥0 :=
  (bs.map fun B => (Ioo B.lo B.hi).indicator (fun t => Real.toNNReal (B.base-phase t)) x).sum

 theorem bandsDensity_measurable {phase : ℝ → ℝ} (hp : Measurable phase) (bs : List Energy.BandBlock) :
    Measurable (bandsDensity phase bs) := by
  induction bs with
  | nil => exact measurable_const
  | cons B bs ih => exact (((measurable_const.sub hp).real_toNNReal).indicator measurableSet_Ioo).add ih

 theorem bandsMeasure_eq_axis {phase : ℝ → ℝ} (hp : Measurable phase) (bs : List Energy.BandBlock) :
    Banded.bandsMeasure phase bs = axisMeasure (bandsDensity phase bs) := by
  induction bs with
  | nil => simp [Banded.bandsMeasure,axisMeasure,bandsDensity]
  | cons B bs ih =>
    rw [Banded.bandsMeasure,ih,bandMeasure_eq_realDensityMeasure,realDensityMeasure_eq_axis]
    exact (axisMeasure_add (((measurable_const.sub hp).real_toNNReal).indicator measurableSet_Ioo)).symm

 theorem piecesDensity_coe (ps : List Piece) (hw : ∀ p ∈ ps, 0 ≤ p.w) (x : ℝ) :
    (piecesDensity ps x : ℝ) = (ps.map fun p => if x∈Ioo p.lo p.hi then p.w else 0).sum := by
  induction ps with
  | nil => simp [piecesDensity]
  | cons p ps ih =>
    have hp := hw p (by simp)
    have htail := ih (fun q hq => hw q (List.mem_cons_of_mem p hq))
    change (((Ioo p.lo p.hi).indicator (fun _ => Real.toNNReal p.w) x+piecesDensity ps x : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_add,htail]
    by_cases hx : x∈Ioo p.lo p.hi
    · simp only [Set.indicator_of_mem hx,Real.coe_toNNReal _ hp,List.map_cons,List.sum_cons,if_pos hx]
    · simp only [Set.indicator_of_notMem hx,NNReal.coe_zero,List.map_cons,List.sum_cons,if_neg hx]

 theorem bandsDensity_coe (phase : ℝ → ℝ) (bs : List Energy.BandBlock)
    (hp : ∀ B∈bs, ∀ x∈Icc B.lo B.hi, 0≤B.base-phase x) (x : ℝ) :
    (bandsDensity phase bs x : ℝ) =
      (bs.map fun B => if x∈Ioo B.lo B.hi then B.base-phase x else 0).sum := by
  induction bs with
  | nil => simp [bandsDensity]
  | cons B bs ih =>
    have htail := ih (fun C hC => hp C (List.mem_cons_of_mem B hC))
    change (((Ioo B.lo B.hi).indicator (fun t => Real.toNNReal (B.base-phase t)) x+bandsDensity phase bs x : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_add,htail]
    by_cases hx : x∈Ioo B.lo B.hi
    · have hh := hp B (by simp) x (Ioo_subset_Icc_self hx)
      simp only [Set.indicator_of_mem hx,Real.coe_toNNReal _ hh,List.map_cons,List.sum_cons,if_pos hx]
    · simp only [Set.indicator_of_notMem hx,NNReal.coe_zero,List.map_cons,List.sum_cons,if_neg hx]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.pieceMeasure_eq_axis
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.bandsMeasure_eq_axis
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.bandsDensity_coe
