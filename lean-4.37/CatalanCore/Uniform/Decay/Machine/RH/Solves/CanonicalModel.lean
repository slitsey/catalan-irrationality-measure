module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelSystem

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Matrix CatalanMeasure.Parametric
namespace Solves

noncomputable def Charts.modelTransition {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (κ t : ℂ) (o : Offset P) (parity : Fin 2) : Transition X.cover 4 := by
  classical
  exact if h : ‖κ‖ = 1 ∧ ‖t‖ = 1 then (X.model_transition h.1 h.2 o parity).choose
    else ⟨fun _ _ _ => 1, fun _ _ => differentiableOn_const _,
      fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩

theorem Charts.modelTransition_eq {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (κ t : ℂ) (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (i j : Fin X.count)
    (z : ℂ) (hz : z ∈ X.cover.U i ∩ X.cover.U j) (him : z.im ≠ 0) :
    (X.modelTransition κ t o parity).Q i j z =
      (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹ := by
  classical
  unfold Charts.modelTransition
  rw [dif_pos (And.intro hκ ht)]
  exact (X.model_transition hκ ht o parity).choose_spec i j z hz him

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

