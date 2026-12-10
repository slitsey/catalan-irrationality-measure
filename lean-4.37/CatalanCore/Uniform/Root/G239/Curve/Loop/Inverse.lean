module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

/-- An approximate inverse gives a lower derivative bound without locating its zeros. -/
theorem norm_lower_of_inverse_defect (B J : ℂ) (M η : ℝ)
    (hJ : ‖J‖ ≤ M) (hdef : ‖1-J*B‖ ≤ η) :
    1-η ≤ M*‖B‖ := by
  have ht := norm_add_le (1-J*B) (J*B)
  have he : (1-J*B)+(J*B)=(1:ℂ) := by ring
  rw [he,norm_one,norm_mul] at ht
  have hm := mul_le_mul_of_nonneg_right hJ (norm_nonneg B)
  linarith

theorem norm_div_le_of_lower (A B : ℂ) (a b : ℝ)
    (ha : ‖A‖ ≤ a) (hb : b ≤ ‖B‖) (hbpos : 0<b) : ‖A/B‖ ≤ a/b := by
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg A).trans ha) ha hbpos hb

#print axioms norm_lower_of_inverse_defect
#print axioms norm_div_le_of_lower
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
