module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Finite
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded
open MeasureTheory Set
open scoped ENNReal NNReal
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

/-- Positive combined real density on an opened band. -/
noncomputable def bandMeasure (phase : ℝ → ℝ) (B : Energy.BandBlock) : Measure ℂ :=
  ((volume.restrict (Ioc B.lo B.hi)).withDensity
    (fun x => (Real.toNNReal (B.base-phase x) : ℝ≥0∞))).map (Complex.ofReal)

noncomputable def bandsMeasure (phase : ℝ → ℝ) : List Energy.BandBlock → Measure ℂ
  | [] => 0
  | B::bs => bandMeasure phase B+bandsMeasure phase bs

 theorem integral_band {f : ℂ → ℝ} {phase : ℝ → ℝ} (hp : Measurable phase)
    (B : Energy.BandBlock) (hB : B.lo ≤ B.hi)
    (hpos : ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-phase x) :
    (∫ z, f z ∂bandMeasure phase B)=∫ x in B.lo..B.hi, f x*(B.base-phase x) := by
  have hNN : Measurable (fun x : ℝ => Real.toNNReal (B.base-phase x)) :=
    (measurable_const.sub hp).real_toNNReal
  unfold bandMeasure
  rw [Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_smul hNN]
  rw [intervalIntegral.integral_of_le hB]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (hpos x ⟨hx.1.le,hx.2⟩),mul_comm]

 theorem integrable_band {f : ℂ → ℝ} {phase : ℝ → ℝ}
    (hf : Continuous (fun x : ℝ => f x)) (hp : Measurable phase)
    (B : Energy.BandBlock) (hB : B.lo ≤ B.hi)
    (hc : ContinuousOn phase (Icc B.lo B.hi))
    (hpos : ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-phase x) :
    Integrable f (bandMeasure phase B) := by
  unfold bandMeasure
  apply Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integrable_map_iff.2
  apply (integrable_withDensity_iff_integrable_smul ((measurable_const.sub hp).real_toNNReal)).2
  have hi : IntegrableOn (fun x : ℝ => (B.base-phase x)*f x) (Ioc B.lo B.hi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp
      (((continuousOn_const.sub hc).mul hf.continuousOn).intervalIntegrable_of_Icc hB)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  change (B.base-phase x)*f (x:ℂ) = (Real.toNNReal (B.base-phase x):ℝ)*f (x:ℂ)
  rw [Real.coe_toNNReal _ (hpos x ⟨hx.1.le,hx.2⟩)]

 theorem integrable_bands {f : ℂ → ℝ} {phase : ℝ → ℝ}
    (hf : Continuous (fun x : ℝ => f x)) (hp : Measurable phase) (bs : List Energy.BandBlock)
    (hb : ∀ B ∈ bs, B.lo ≤ B.hi ∧ ContinuousOn phase (Icc B.lo B.hi) ∧
      ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-phase x) : Integrable f (bandsMeasure phase bs) := by
  induction bs with
  | nil => simp [bandsMeasure]
  | cons B bs ih =>
    have hB := hb B (by simp)
    exact (integrable_band hf hp B hB.1 hB.2.1 hB.2.2).add_measure
      (ih fun C hC => hb C (List.mem_cons_of_mem B hC))

 theorem integral_bands {f : ℂ → ℝ} {phase : ℝ → ℝ}
    (hf : Continuous (fun x : ℝ => f x)) (hp : Measurable phase) (bs : List Energy.BandBlock)
    (hb : ∀ B ∈ bs, B.lo ≤ B.hi ∧ ContinuousOn phase (Icc B.lo B.hi) ∧
      ∀ x ∈ Icc B.lo B.hi, 0 ≤ B.base-phase x) :
    (∫ z, f z ∂bandsMeasure phase bs)=
      (bs.map fun B => ∫ x in B.lo..B.hi, f x*(B.base-phase x)).sum := by
  induction bs with
  | nil => simp [bandsMeasure]
  | cons B bs ih =>
    have hB := hb B (by simp)
    have ht := fun C hC => hb C (List.mem_cons_of_mem B hC)
    rw [bandsMeasure,integral_add_measure (integrable_band hf hp B hB.1 hB.2.1 hB.2.2)
      (integrable_bands hf hp bs ht),integral_band hp B hB.1 hB.2.2,ih ht]
    rfl
#print axioms integral_bands
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded


