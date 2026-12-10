module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

 theorem quartic_first_correction_error (A B C D E K δ : ℂ) (b c d e r : ℝ)
    (hroot : A+B*δ+C*δ^2+D*δ^3+E*δ^4=0)
    (hB : ‖1-K*B‖≤b) (hC : ‖K*C‖≤c) (hD : ‖K*D‖≤d) (hE : ‖K*E‖≤e)
    (hδ : ‖δ‖≤r) :
    ‖δ+K*A‖≤b*r+c*r^2+d*r^3+e*r^4 := by
  have hid : δ+K*A=(1-K*B)*δ-K*C*δ^2-K*D*δ^3-K*E*δ^4 := by
    linear_combination K*hroot
  have hb : 0≤b := (norm_nonneg _).trans hB
  have hc : 0≤c := (norm_nonneg _).trans hC
  have hd : 0≤d := (norm_nonneg _).trans hD
  have he : 0≤e := (norm_nonneg _).trans hE
  have hr : 0≤r := (norm_nonneg _).trans hδ
  rw [hid]
  calc
    ‖(1-K*B)*δ-K*C*δ^2-K*D*δ^3-K*E*δ^4‖ ≤
        ‖(1-K*B)*δ‖+‖K*C*δ^2‖+‖K*D*δ^3‖+‖K*E*δ^4‖ := by
      have h1 := norm_sub_le ((1-K*B)*δ) (K*C*δ^2)
      have h2 := norm_sub_le ((1-K*B)*δ-K*C*δ^2) (K*D*δ^3)
      have h3 := norm_sub_le ((1-K*B)*δ-K*C*δ^2-K*D*δ^3) (K*E*δ^4)
      linarith
    _ = ‖1-K*B‖*‖δ‖+‖K*C‖*‖δ‖^2+‖K*D‖*‖δ‖^3+‖K*E‖*‖δ‖^4 := by
      simp only [norm_mul,norm_pow]
    _ ≤ _ := by
      gcongr

#print axioms quartic_first_correction_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
