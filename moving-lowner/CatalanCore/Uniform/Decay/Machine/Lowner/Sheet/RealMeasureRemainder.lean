module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealVariableMeasure
public import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Decay.ComplexEnergy
open scoped ComplexConjugate

/-- The actual positive real charge is the combined gaps-and-bands measure
with its already dominated node measure removed. -/
noncomputable def realRemainder (total nodes : Measure ℂ) : Measure ℂ := total-nodes

 theorem realRemainder_decomposition {total nodes : Measure ℂ} [IsFiniteMeasure nodes]
    (h : nodes ≤ total) : realRemainder total nodes+nodes=total := Measure.sub_add_cancel_of_le h

 theorem realRemainder_ball {total nodes : Measure ℂ} {b A : ℝ} (h : BallMajA total b A 1) :
    BallMajA (realRemainder total nodes) b A 1 := BallArcAux.dominated h Measure.sub_le

 theorem realRemainder_carrier {total nodes : Measure ℂ} {K : Set ℂ}
    (h : ∀ᵐ z ∂total, z ∈ K) : ∀ᵐ z ∂realRemainder total nodes, z ∈ K :=
  (Measure.sub_le : total-nodes ≤ total).absolutelyContinuous.ae_le h

 theorem realRemainder_real {total nodes : Measure ℂ} (h : ∀ᵐ z ∂total, z.im=0) :
    ∀ᵐ z ∂realRemainder total nodes, z.im=0 :=
  (Measure.sub_le : total-nodes ≤ total).absolutelyContinuous.ae_le h

 theorem realRemainder_symmetric {total nodes : Measure ℂ} (h : ∀ᵐ z ∂total, z.im=0) :
    (realRemainder total nodes).map conj=realRemainder total nodes := by
  calc
    _ = (realRemainder total nodes).map id := Measure.map_congr ((realRemainder_real h).mono (fun z hz => by
      apply Complex.ext <;> simp [hz]))
    _ = _ := Measure.map_id

 theorem realRemainder_signed_cauchy {total nodes : Measure ℂ}
    [IsFiniteMeasure total] [IsFiniteMeasure nodes] (h : nodes ≤ total)
    {K : Set ℂ} (hK : IsClosed K) (ht : ∀ᵐ z ∂total, z ∈ K) (hn : ∀ᵐ z ∂nodes, z ∈ K)
    {z : ℂ} (hz : z ∉ K) :
    cauchyTransform (realRemainder total nodes) z-cauchyTransform nodes z =
      cauchyTransform total z-2*cauchyTransform nodes z := by
  haveI : IsFiniteMeasure (realRemainder total nodes) := by
    change IsFiniteMeasure (total-nodes)
    infer_instance
  have hi := cauchy_kernel_integrable hK (realRemainder_carrier (nodes := nodes) ht) hz
  have hj := cauchy_kernel_integrable hK hn hz
  have he := cauchyTransform_add (realRemainder total nodes) nodes z hi hj
  rw [realRemainder_decomposition h] at he
  linear_combination -he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realRemainder_decomposition
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realRemainder_signed_cauchy
