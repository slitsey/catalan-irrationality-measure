module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Phases
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Arc

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
namespace Solves

/-- The actual weights have one arc good for every gap phase, offset and parity. -/
theorem regular_arc {P : Parameters} (C : Curve P) :
    ∃ θ L : ℝ, 0 < L ∧ Regular C θ L := by
  let O := Offset P × Fin 2
  let K := {κ : ℂ // ‖κ‖ = 1}
  let v : O → ℤ := fun o => ((offset P o.1).n : ℤ)
  let w : O → K → ℂ → Fin 9 → Fin 4 → ℂ → ℂ :=
    fun o κ t => weights P o.1 o.2 κ.val t
  obtain ⟨S, hS⟩ := finite_bad_phases C.toEnds v w
    (fun o κ t ht => weights_analytic C o.1 o.2 κ.val t κ.property ht)
    (fun o κ t ht => weights_product C o.1 o.2 κ.val t κ.property ht)
    (fun o κ κ' t t' ht ht' =>
      weights_relative P o.1 o.2 κ.val κ'.val t t' κ.property κ'.property ht ht')
  obtain ⟨θ, L, hL, havoid⟩ := exists_phase_arc S
  refine ⟨θ, L, hL, ?_⟩
  intro o parity κ hκ φ hφ f hf
  exact hS (o, parity) ⟨κ, hκ⟩ (Complex.exp (φ * Complex.I))
    (by simp [Complex.norm_exp]) (havoid φ hφ) f hf

end Solves
end CatalanCore.Uniform.Decay.Machine.RH
