module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Conjugation
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem upper_row_entry {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : 0 < z.im) (r : ℂ) :
    outer C j z 2 2*(-r⁻¹)*(outer C j z 0 0)⁻¹ =
      -(Complex.exp ((P.n0*j : ℝ)*(C.g 2 z-C.g 0 z))*r⁻¹) := by
  simp [outer,phase,hz.le,mul_sub,Complex.exp_sub,div_eq_mul_inv]
  ring

theorem upper_column_entry {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : 0 < z.im) (r : ℂ) :
    outer C j z 3 3*(-r⁻¹)*(outer C j z 2 2)⁻¹ =
      -(Complex.exp ((P.n0*j : ℝ)*(C.g 3 z-C.g 2 z))*r⁻¹) := by
  simp [outer,phase,hz.le,mul_sub,Complex.exp_sub,div_eq_mul_inv]
  ring

theorem upper_first_entry_norm {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : 0 < z.im)
    (q ρ : ℂ) : ‖outer C j z 1 1*(q*ρ)*(outer C j z 0 0)⁻¹‖ =
      ‖ρ‖*‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 z)-C.g 0 z))*q‖ := by
  have hc : outer C j z 1 1*(q*ρ)*(outer C j z 0 0)⁻¹ =
      freePhase C j*Complex.exp ((P.n0*j : ℝ)*(C.g 1 z-C.g 0 z))*(q*ρ) := by
    simp [outer,phase,hz.le,mul_sub,Complex.exp_sub,div_eq_mul_inv]
    ring
  have he : ‖Complex.exp ((P.n0*j : ℝ)*(C.g 1 z-C.g 0 z))‖ =
      ‖Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 z)-C.g 0 z))‖ := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.star_def]
  rw [hc]
  simp only [norm_mul,freePhase_norm,one_mul,he]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
