module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

theorem exists_unit_box_coordinates {ι : Type*} (x c r : ι → ℝ)
    (hr : ∀ i, 0<r i) (hx : ∀ i, |x i-c i|≤r i) :
    ∃ η : ι → ℝ, (∀ i, |η i|≤1) ∧ ∀ i, x i=c i+η i*r i := by
  refine ⟨fun i => (x i-c i)/r i,?_,?_⟩
  · intro i
    rw [abs_div,abs_of_pos (hr i)]
    exact (div_le_one (hr i)).2 (hx i)
  · intro i
    field_simp [ne_of_gt (hr i)]
    <;> ring

#print axioms exists_unit_box_coordinates
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
