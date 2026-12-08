module
public import CatalanCore.Carried.PiWithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory
open scoped ENNReal BigOperators

theorem weighted_map_pi_lintegral {I α β : Type*} [Fintype I]
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SigmaFinite μ]
    (ν : Measure β) [SigmaFinite ν] (f : α → β) (hf : AEMeasurable f μ)
    (d : α → ℝ≥0∞) (hd : Measurable d) (hdf : ∀ a, d a ≠ ∞)
    (hm : Measure.map f (μ.withDensity d) = ν) (F : (I → β) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q : I → α, (∏ i, d (q i))*F (fun i => f (q i)) ∂Measure.pi (fun _ => μ)) =
      ∫⁻ z : I → β, F z ∂Measure.pi (fun _ => ν) := by
  haveI : SigmaFinite (μ.withDensity d) := SigmaFinite.withDensity_of_ne_top' hdf
  have hfw : AEMeasurable f (μ.withDensity d) := hf.mono_ac (withDensity_absolutelyContinuous _ _)
  haveI : SigmaFinite (Measure.map f (μ.withDensity d)) := by rw [hm]; infer_instance
  have hfp : AEMeasurable (fun q : I → α => fun i => f (q i)) (Measure.pi fun _ => μ) :=
    .of_eval fun i => hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval (fun _ : I => μ) i)
  have hfpw : AEMeasurable (fun q : I → α => fun i => f (q i))
      (Measure.pi fun _ => μ.withDensity d) :=
    .of_eval fun i => hfw.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : I => μ.withDensity d) i)
  have hmap : Measure.map (fun q : I → α => fun i => f (q i))
      (Measure.pi fun _ => μ.withDensity d) = Measure.pi (fun _ : I => ν) := by
    rw [Measure.pi_map_pi (fun _ => hfw)]
    simp_rw [hm]
  calc
    _ = ∫⁻ q : I → α, F (fun i => f (q i)) ∂Measure.pi (fun _ => μ.withDensity d) := by
      rw [CatalanCore.Carried.Pi.pi_withDensity (fun _ : I => μ) (fun _ => hd)]
      exact (lintegral_withDensity_eq_lintegral_mul₀
        (Finset.measurable_prod _ fun i _ => hd.comp (measurable_pi_apply i)).aemeasurable
        (hF.comp_aemeasurable hfp)).symm
    _ = _ := by
      rw [← hmap]
      exact (lintegral_map' hF.aemeasurable hfpw).symm

#print axioms weighted_map_pi_lintegral
end CatalanCore.Uniform.Decay.Machine.Lowner

