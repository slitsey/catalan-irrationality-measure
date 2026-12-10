module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhaseRelations

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex

/-- Scalar cancellations behind the upper-side block normalization. -/
theorem normalization_coefficients (σ κ sign Q D s T a b x h v : ℂ)
    (hσ : σ ^ 2 = 1) (hκ : κ ≠ 0) (hQ : Q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hh : h ≠ 0) (hv : v ≠ 0)
    (hT : T * a = sign * σ * κ ^ 2) :
    (σ * κ⁻¹ * x) * (σ * b * Q) / (x * b * h) = h⁻¹ * (κ⁻¹ * Q) ∧
    (σ * κ⁻¹ * x) * (D * T) / (x / a / h) = h * (sign * κ * D) ∧
    (σ * v) * (s * (σ * b * Q)⁻¹) / (v / b * κ⁻¹) = κ * s * Q⁻¹ := by
  have hσne : σ ≠ 0 := by intro he; simp [he] at hσ
  have hTi : T = sign * σ * κ ^ 2 / a := (eq_div_iff ha).mpr hT
  rw [hTi]
  constructor
  · field_simp
    ring_nf
    simp [hσ]
  constructor
  · field_simp
    ring_nf
    simp [hσ]
  · field_simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

