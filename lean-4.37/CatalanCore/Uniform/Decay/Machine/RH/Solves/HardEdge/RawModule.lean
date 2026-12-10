module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhysicalOrders
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhysicalInverseOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

/-- Once the ordinary boundary germs are established, the raw hard-edge frame gives exact local quotients across minus one. -/
theorem rawFrame_quotient (p : Beta.Tuple) (t k : ℂ) {U V : Set ℂ} {m : ℂ} (hm : m ≠ 0)
    {H d : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticAt ℂ H (-1)) (hH0 : H (-1) ≠ 0)
    (hd : AnalyticAt ℂ d (-1)) (hd0 : d (-1) ≠ 0)
    (hE : AnalyticAt ℂ E (-1)) (hE0 : IsUnit (E (-1)))
    (hF : SimpleEnd.ExactFrame (U \ {(-1 : ℂ)}) p t k
      (fun z => rawFrame p m (phaseRoot H z) (d z) (E z) z))
    (hV : IsOpen V) (hVU : V ⊆ U) {v : ℂ → Fin 4 → ℂ} (hv : RowOn V p t k v) :
    ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (rawFrame p m (phaseRoot H z) (d z) (E z) z)⁻¹ := by
  obtain ⟨B, hB, hInv⟩ := rawFrame_inverse_rows p hm hH hH0 hd hd0 hE hE0
  exact quotient_at_hard_edge hF hV hVU B hB.le hInv hv

/-- The same raw frame recovers the physical endpoint conditions for every holomorphic multiplier. -/
theorem rawFrame_multiply (p : Beta.Tuple) (t k : ℂ) {U V : Set ℂ} {m : ℂ} (hm : m ≠ 0)
    {H d : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticAt ℂ H (-1)) (hH0 : H (-1) ≠ 0)
    (hd : ContinuousAt d (-1)) (hE : ContinuousAt E (-1))
    (hF : SimpleEnd.ExactFrame (U \ {(-1 : ℂ)}) p t k
      (fun z => rawFrame p m (phaseRoot H z) (d z) (E z) z))
    (hV : IsOpen V) (hVU : V ⊆ U) {h : ℂ → Fin 4 → ℂ} (hh : DifferentiableOn ℂ h V) :
    RowOn V p t k (fun z => h z ᵥ* rawFrame p m (phaseRoot H z) (d z) (E z) z) := by
  obtain ⟨B, hB, hOrder⟩ := rawFrame_columns p hm hH hH0 hd hE
  exact multiply_at_hard_edge hF hV hVU B hB.le hOrder hh

#print axioms rawFrame_quotient
#print axioms rawFrame_multiply
end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

