module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelParameter

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- One phase neighborhood works for all offsets, parities, and points of a compact set. -/
theorem CurveData.model_uniform_continuity {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ X.U \ marked C)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, ∀ o parity z, z ∈ K → z.im ≠ 0 →
      ‖physicalModel (offset P o) (sign P o parity) κ' X.H z -
        physicalModel (offset P o) (sign P o parity) κ X.H z‖ ≤ ε ∧
      ‖(physicalModel (offset P o) (sign P o parity) κ' X.H z)⁻¹ -
        (physicalModel (offset P o) (sign P o parity) κ X.H z)⁻¹‖ ≤ ε := by
  have hKm : ∀ z ∈ K, z ≠ -1 := by
    intro z hz he
    exact (hKU hz).2 (by simp [he, marked])
  rw [Filter.eventually_all]
  intro o
  rw [Filter.eventually_all]
  intro parity
  exact X.model_parameter_continuity (offset P o) (by simp [sign, norm_zpow]) K hK
    (fun z hz => (hKU hz).1) hKm hκ hε

#print axioms CurveData.model_uniform_continuity

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
