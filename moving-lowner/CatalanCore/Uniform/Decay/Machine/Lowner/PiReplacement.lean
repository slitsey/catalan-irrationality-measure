module
public import CatalanCore.Carried.PiRefresh
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory
open scoped ENNReal

theorem lintegral_pi_replace_le {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : I) (a : X i)
    (hi : μ i=Measure.dirac a) (ν : Measure (X i)) [SigmaFinite ν]
    (F : (∀ j, X j) → ℝ≥0∞) (hF : Measurable F) (w C : ℝ≥0∞) (hw : w≠∞) (hC : C≠∞)
    (hpoint : ∀ q, w*F (Function.update q i a) ≤ C*∫⁻ t, F (Function.update q i t) ∂ν) :
    w*(∫⁻ q, F q ∂Measure.pi μ) ≤ C*∫⁻ q, F q ∂Measure.pi (Function.update μ i ν) := by
  haveI : IsProbabilityMeasure (μ i) := by rw [hi]; infer_instance
  have hfu : Measurable (fun q : (∀ j, X j) × X i => F (Function.update q.1 i q.2)) :=
    hF.comp measurable_update'
  have ha : ∀ᵐ t ∂μ i, t=a := by rw [hi]; simp
  have hae : ∀ᵐ q ∂Measure.pi μ, w*F q ≤ C*∫⁻ t, F (Function.update q i t) ∂ν := by
    filter_upwards [Measure.tendsto_eval_ae_ae.eventually ha] with q hq
    have he : Function.update q i a=q := Function.update_eq_self_iff.mpr hq.symm
    simpa only [he] using hpoint q
  have hmp := CatalanCore.Carried.Pi.measurePreserving_update_replace μ i ν
  have hiter : (∫⁻ q, ∫⁻ t, F (Function.update q i t) ∂ν ∂Measure.pi μ) =
      ∫⁻ q, F q ∂Measure.pi (Function.update μ i ν) := by
    rw [← lintegral_prod _ hfu.aemeasurable, ← hmp.map_eq]
    exact (lintegral_map' hF.aemeasurable hmp.measurable.aemeasurable).symm
  calc
    _ = ∫⁻ q, w*F q ∂Measure.pi μ := (lintegral_const_mul' w F hw).symm
    _ ≤ ∫⁻ q, C*∫⁻ t, F (Function.update q i t) ∂ν ∂Measure.pi μ := lintegral_mono_ae hae
    _ = C*(∫⁻ q, ∫⁻ t, F (Function.update q i t) ∂ν ∂Measure.pi μ) :=
      lintegral_const_mul' C _ hC
    _ = _ := congrArg (C*·) hiter

#print axioms lintegral_pi_replace_le
end CatalanCore.Uniform.Decay.Machine.Lowner
