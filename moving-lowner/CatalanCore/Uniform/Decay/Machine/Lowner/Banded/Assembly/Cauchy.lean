module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ChargeRepresentation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CauchyAlgebra
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open LownerSheet

/-- Combine the arc and signed real transforms before invoking jump uniqueness.
The real transform can contain arbitrary varying band densities. -/
theorem cauchy_assembly {ι : Type} [Fintype ι] (S : LegSystem ι)
    (arc realCharge nodes : Measure ℂ) [IsFiniteMeasure arc] [IsFiniteMeasure realCharge]
    (hArc : ∀ᵐ z ∂arc, z ∈ S.supp) (hReal : ∀ᵐ z ∂realCharge, z ∈ S.supp)
    (arcT realT : ℂ → ℂ)
    (hT : ∀ z ∉ S.supp, S.T z=arcT z+realT z)
    (ha : ∀ z ∉ S.supp, arcT z=cauchyTransform arc z)
    (hr : ∀ z ∉ S.supp, realT z=cauchyTransform realCharge z-cauchyTransform nodes z) :
    ∀ z ∉ S.supp, S.T z=cauchyTransform (arc+realCharge) z-cauchyTransform nodes z := by
  intro z hz
  rw [hT z hz,ha z hz,hr z hz,cauchyTransform_add _ _ z
    (cauchy_kernel_integrable S.isClosed_supp hArc hz)
    (cauchy_kernel_integrable S.isClosed_supp hReal hz)]
  ring
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.cauchy_assembly
