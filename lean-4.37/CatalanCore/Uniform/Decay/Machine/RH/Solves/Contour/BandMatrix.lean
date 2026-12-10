module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandCore
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Matrix Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- Diagonal normalization of a row swap, including its inverse entry. -/
theorem rowSwap_sandwich (d e : Fin 4 → ℂ) (hd : ∀ a, d a ≠ 0) (he : ∀ a, e a ≠ 0)
    (a : ℂ) (ha : a ≠ 0) (h1 : d 1 = e 1) (h3 : d 3 = e 3)
    (hp : d 0*d 2 = e 0*e 2) :
    diagonal d * rowSwap a * (diagonal e)⁻¹ = rowSwap (d 0*a*(e 2)⁻¹) := by
  have h20 : d 2*(-a⁻¹)*(e 0)⁻¹ = -(d 0*a*(e 2)⁻¹)⁻¹ := by
    field_simp [ha,he 0,he 2,hd 0]
    first | linear_combination hp | linear_combination -hp
  ext r s
  rw [diagonal_sandwich d e he]
  fin_cases r <;> fin_cases s <;> simp [rowSwap,h1,h3,he]
  simpa [mul_assoc] using h20

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

