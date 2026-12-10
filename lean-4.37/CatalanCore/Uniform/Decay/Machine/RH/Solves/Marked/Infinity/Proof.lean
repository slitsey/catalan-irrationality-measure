module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Construction

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Bornology CatalanMeasure.Parametric

theorem infinity_chart {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ) :
    ∃ U : Set ℂ, U ∈ cobounded ℂ ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨R, _, hLocal⟩ := Infinity.infinity_local hP C hδ D hD
  exact ⟨Infinity.exterior R, Infinity.exterior_cobounded R, hLocal⟩

#print axioms infinity_chart

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
