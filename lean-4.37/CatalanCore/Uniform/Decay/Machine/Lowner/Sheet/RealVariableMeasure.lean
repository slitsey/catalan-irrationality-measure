module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CauchyAlgebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Particle
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Measure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Decay.ComplexEnergy
open scoped ENNReal NNReal

/-- Positive real-axis density; constants and occupied bands use this same measure. -/
noncomputable def realDensityMeasure (f : ℝ → ℝ≥0) (a b : ℝ) : Measure ℂ :=
  ((volume.restrict (Ioc a b)).withDensity (fun x => (f x : ℝ≥0∞))).map Complex.ofReal

 theorem realDensityMeasure_cauchy {f : ℝ → ℝ≥0} (hf : Measurable f)
    {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    cauchyTransform (realDensityMeasure f a b) z =
      ∫ x in a..b, (f x : ℝ) • (z-(x : ℂ))⁻¹ := by
  unfold cauchyTransform realDensityMeasure
  rw [Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_smul hf,intervalIntegral.integral_of_le hab]
  simp only [NNReal.smul_def]

 theorem realDensityMeasure_real (f : ℝ → ℝ≥0) (a b : ℝ) :
    ∀ᵐ z ∂realDensityMeasure f a b, z.im = 0 := by
  apply (ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet).mpr
  exact Eventually.of_forall (fun x => ofReal_im x)

 theorem realDensityMeasure_carrier (f : ℝ → ℝ≥0) (a b : ℝ) :
    ∀ᵐ z ∂realDensityMeasure f a b, z ∈ Complex.ofReal '' Icc a b := by
  have hK : IsClosed (Complex.ofReal '' Icc a b) := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  apply (ae_map_iff Complex.continuous_ofReal.measurable.aemeasurable hK.measurableSet).mpr
  apply (withDensity_absolutelyContinuous (volume.restrict (Ioc a b)) (fun x => (f x : ℝ≥0∞))).ae_le
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun x hx => ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩)

 theorem realDensityMeasure_support (f : ℝ → ℝ≥0) (a b : ℝ) :
    (realDensityMeasure f a b).support ⊆ Complex.ofReal '' Icc a b :=
  Measure.support_subset_of_isClosed (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    (realDensityMeasure_carrier f a b)

 theorem realDensityMeasure_ball {f : ℝ → ℝ≥0} (a b M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc a b, (f x : ℝ) ≤ M) :
    BallMajA (realDensityMeasure f a b) (1+|a|+|b|) (2*M) 1 := by
  unfold realDensityMeasure
  rw [restrict_Ioc_eq_restrict_Icc]
  apply BallArcAux.real_density_ballMajA a b M hM
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hf x hx)

 theorem realDensityMeasure_add {f g : ℝ → ℝ≥0} (hf : Measurable f) (a b : ℝ) :
    realDensityMeasure (fun x => f x+g x) a b = realDensityMeasure f a b+realDensityMeasure g a b := by
  unfold realDensityMeasure
  have he : (fun x => ((f x+g x : ℝ≥0) : ℝ≥0∞)) =
      (fun x => (f x : ℝ≥0∞))+(fun x => (g x : ℝ≥0∞)) := by funext x; simp
  rw [he,withDensity_add_left hf.coe_nnreal_ennreal,Measure.map_add _ _ Complex.continuous_ofReal.measurable]

 theorem bandMeasure_eq_realDensityMeasure (phase : ℝ → ℝ) (B : Energy.BandBlock) :
    Banded.bandMeasure phase B = realDensityMeasure (fun x => Real.toNNReal (B.base-phase x)) B.lo B.hi := rfl

 theorem intervalPiece_eq_realDensityMeasure (p : CatalanCore.Uniform.Decay.Nodes.Piece) :
    CatalanCore.Uniform.Decay.Class.intervalPieceMeasure p =
      realDensityMeasure (fun _ => Real.toNNReal p.w) p.lo p.hi := by
  rw [realDensityMeasure,withDensity_const,Measure.map_smul _ Complex.continuous_ofReal.measurable.aemeasurable]
  rfl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realDensityMeasure_cauchy
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realDensityMeasure_ball
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realDensityMeasure_add
