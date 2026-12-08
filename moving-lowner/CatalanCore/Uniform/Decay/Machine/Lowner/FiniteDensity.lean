module
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory
open scoped ENNReal BigOperators

theorem withDensity_finset_sum {I X : Type*} [MeasurableSpace X]
    (A : Finset I) (μ : I → Measure X) (f : X → ℝ≥0∞) :
    (∑ i∈A,μ i).withDensity f=∑ i∈A,(μ i).withDensity f := by
  rw [← Finset.sum_coe_sort A μ, ← Measure.sum_fintype, withDensity_sum,
    Measure.sum_fintype]
  exact Finset.sum_coe_sort A (fun i => (μ i).withDensity f)

end CatalanCore.Uniform.Decay.Machine.Lowner

