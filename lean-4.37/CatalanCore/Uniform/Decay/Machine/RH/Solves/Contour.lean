module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Adapted
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Proof

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- Choose the common first lenses and band openings. -/
theorem adapted_lenses {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : Lenses, D.Adapted C δ := by
  exact C.exists_adapted_lenses hP hδ

#print axioms adapted_lenses

/-- One chart theorem for every ordinary point, on or off a contour. -/
theorem contour_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : z ∉ marked C) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U) := by
  exact ContourProof.contour_chart_proof hP C hδ D hD z hz
end Solves
end CatalanCore.Uniform.Decay.Machine.RH


