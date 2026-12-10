module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

/-- One residual correction improves an already certified root enclosure. -/
theorem corrected_root_error {A B C D E u : ℂ} {b c d e r : ℝ}
    (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) (hd : ‖D‖ ≤ d) (he : ‖E‖ ≤ e)
    (hroot : A+(1-B)*u+C*u^2+D*u^3+E*u^4=0) :
    ‖u+A‖ ≤ b*r+c*r^2+d*r^3+e*r^4 := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hex : u+A = B*u-C*u^2-D*u^3-E*u^4 := by
    linear_combination hroot
  rw [hex]
  calc
    _ ≤ ‖B*u-C*u^2-D*u^3‖+‖E*u^4‖ := norm_sub_le _ _
    _ ≤ (‖B*u-C*u^2‖+‖D*u^3‖)+‖E*u^4‖ := by
      gcongr; exact norm_sub_le _ _
    _ ≤ ((‖B*u‖+‖C*u^2‖)+‖D*u^3‖)+‖E*u^4‖ := by
      gcongr; exact norm_sub_le _ _
    _ = ‖B‖*‖u‖+‖C‖*‖u‖^2+‖D‖*‖u‖^3+‖E‖*‖u‖^4 := by
      simp only [norm_mul,norm_pow]
    _ ≤ _ := by gcongr

#print axioms corrected_root_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
