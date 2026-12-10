module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Algebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- Homogeneous uniqueness excludes a zero of the Beta determinant. -/
theorem det_ne_zero_of_uniqueness {p : Beta.Tuple} (hp : p.Adm) {t k : ℂ}
    (hzero : ∀ v, Beta.IsRow p t k 0 v → ∀ z : ℂ, z.im ≠ 0 → v z = 0) :
    Beta.D p t k ≠ 0 := by
  intro hD
  obtain ⟨v, hv, z, hz, hvz⟩ := Beta.exists_row hp hD
  exact hvz (hzero v hv z hz)

/-- The chart bounds supply actual solutions for every bounded word offset. -/
theorem solutions_from_bounds {P : Parameters} (hP : Admissible P) {C : Curve P}
    {δ θ L : ℝ} {D : Lenses} (X : Charts P C δ D) (hX : ChartBounds X θ L) :
    ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) → ∀ o : Offset P,
        (Beta.tuple P j o).Adm ∧ Beta.D (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ∃ Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
          Beta.IsSol (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k Y := by
  obtain ⟨B, hB⟩ := hX
  filter_upwards [eventually_offsets_adm hP, hB] with j hj hjB
  intro φ hφ k hk o
  have hzero := (hjB φ hφ k hk o).1
  have hD := det_ne_zero_of_uniqueness (hj o) hzero
  exact ⟨hj o, hD, Beta.exists_sol (hj o) hD⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
