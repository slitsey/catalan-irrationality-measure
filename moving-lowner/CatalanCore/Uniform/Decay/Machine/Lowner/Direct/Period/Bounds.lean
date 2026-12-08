module
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

theorem norm_lower_of_square_residual (w : ℂ) (δ : ℝ)
    (hδ : δ < 1) (h : ‖1-w^2‖ ≤ δ) : 1-δ ≤ ‖w‖ := by
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  have htri : (1:ℝ) ≤ δ + ‖w‖^2 := by
    have ht := norm_add_le (1-w^2) (w^2)
    rw [sub_add_cancel, norm_one, norm_pow] at ht
    linarith
  by_cases hw : 1 ≤ ‖w‖
  · have hd : 0 ≤ δ := (norm_nonneg _).trans h
    linarith
  · have hw' : ‖w‖ < 1 := lt_of_not_ge hw
    nlinarith [sq_nonneg ‖w‖]

theorem norm_div_le_of_square_residual (K D R v : ℂ) (δ : ℝ)
    (hδ : δ < 1) (h : ‖1-(v*D*R)^2‖ ≤ δ) :
    ‖K/(D*R)‖ ≤ ‖K*v‖/(1-δ) := by
  have hlo := norm_lower_of_square_residual (v*D*R) δ hδ h
  have hw : v*D*R ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr hδ).trans_le hlo)
  have hv : v ≠ 0 := by
    intro he
    simp [he] at hw
  have he : K/(D*R) = (K*v)/(v*D*R) := by
    rw [mul_assoc v D R]
    field_simp
  rw [he, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hδ) hlo

#print axioms norm_lower_of_square_residual
#print axioms norm_div_le_of_square_residual
end CatalanCore.Uniform.Decay.Machine.Direct
