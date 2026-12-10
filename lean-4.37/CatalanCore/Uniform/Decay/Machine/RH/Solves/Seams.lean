module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamDefs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamProof
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The common seam estimate on each compact ordinary real interval. On the three bands
there is no omitted term; elsewhere the omitted entries are exponentially small.
This statement is shared by the ordinary and marked chart constructions. -/
theorem jump_estimate {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ : ℝ} (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ)
    (I : Fin 9) (K : Set ℝ) (hK : IsCompact K) (hKI : K ⊆ C.interval I \ {0}) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ∀ o : Offset P, ∀ x ∈ K,
      ‖jump C D j t k o I x - model P C j t o I x‖ ≤ A * Real.exp (-c * j) ∧
      (I = 1 ∨ I = 4 ∨ I = 7 → jump C D j t k o I x = model P C j t o I x) := by
  exact jump_estimate_proof hP C hδ D hD I K hK hKI

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

