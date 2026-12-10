module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Matrix Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def columnSwap (a : ℂ) : Mat := !![0,1,0,0; 1,0,0,0; 0,0,0,a; 0,0,-a⁻¹,0]

theorem columnSwap_sandwich (d e : Fin 4 → ℂ) (he : ∀ a, e a ≠ 0)
    (a κ b : ℂ) (ha : a ≠ 0) (hκ : κ ≠ 0) (hb : b ≠ 0)
    (h01 : d 0*(e 1)⁻¹ = 1) (h10 : d 1*(e 0)⁻¹ = κ⁻¹^2)
    (h23 : d 2*a*(e 3)⁻¹ = κ*b) (hp : d 2*d 3 = κ^2*(e 2*e 3)) :
    diagonal d * columnSwap a * (diagonal e)⁻¹ =
      (!![0,1,0,0; κ⁻¹^2,0,0,0; 0,0,0,κ*b; 0,0,-κ/b,0] : Mat) := by
  have h23' : d 2*a = κ*b*e 3 := by
    rw [← div_eq_mul_inv] at h23
    exact (div_eq_iff (he 3)).mp h23
  have hrel : d 3*b = κ*a*e 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hκ (he 3))
    first | linear_combination a*hp-d 3*h23' | linear_combination d 3*h23'-a*hp
  have h32 : d 3*(-a⁻¹)*(e 2)⁻¹ = -κ/b := by
    field_simp [ha,hb,he 2]
    first | linear_combination hrel | linear_combination -hrel
  ext r s
  rw [diagonal_sandwich d e he]
  fin_cases r <;> fin_cases s <;> simp [columnSwap,h01,h10,h23]
  simpa [div_eq_mul_inv,mul_assoc] using h32

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
