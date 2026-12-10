module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Existence

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Filter Topology Set CatalanMeasure.Parametric

/-- The nominal determinant and its solution are supplied by the chart bounds. -/
theorem nominal_solutions_from_bounds {P : Parameters} (hP : Admissible P) {C : Curve P}
    {δ θ L : ℝ} {D : Lenses} (X : Charts P C δ D) (hX : ChartBounds X θ L) :
    ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) →
        (Beta.nominal P j).Adm ∧ Beta.D (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ∃ Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
          Beta.IsSol (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k Y := by
  filter_upwards [StepsProof.solutions_from_bounds hP X hX] with j hj
  intro φ hφ k hk
  have ho : 0 < (Beta.word P).length + 1 := by omega
  simpa only [Beta.tuple, List.take_zero, List.foldl_nil] using hj φ hφ k hk ⟨0, ho⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
