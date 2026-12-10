module

public import CatalanCore.Uniform.Root.G239.Curve.Newton
public import CatalanCore.Uniform.Root.G239.Curve.Remainder

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- A single coefficient inequality bounds the nonlinear part on the whole disc. -/
theorem quartic_newton_lipschitz (A B C D E : ℂ) (r : ℝ) (K : NNReal)
    (hB : B ≠ 0)
    (hbound : 2 * ‖C‖ * r + 3 * ‖D‖ * r ^ 2 + 4 * ‖E‖ * r ^ 3 ≤
      (K : ℝ) * ‖B‖) :
    LipschitzOnWith K
      (fun u => u - (A + B * u + C * u ^ 2 + D * u ^ 3 + E * u ^ 4) / B)
      (Metric.closedBall 0 r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  have hx' : ‖x‖ ≤ r := by simpa using hx
  have hz' : ‖z‖ ≤ r := by simpa using hz
  have hrem := quartic_remainder_sub_bound C D E x z r hx' hz'
  have hid :
      (x - (A + B * x + C * x ^ 2 + D * x ^ 3 + E * x ^ 4) / B) -
      (z - (A + B * z + C * z ^ 2 + D * z ^ 3 + E * z ^ 4) / B) =
      -((C * x ^ 2 + D * x ^ 3 + E * x ^ 4) -
        (C * z ^ 2 + D * z ^ 3 + E * z ^ 4)) / B := by
    field_simp
    <;> ring
  rw [dist_eq_norm, hid, norm_div, norm_neg, dist_eq_norm]
  apply (div_le_iff₀ (norm_pos_iff.mpr hB)).2
  calc
    _ ≤ (2 * ‖C‖ * r + 3 * ‖D‖ * r ^ 2 + 4 * ‖E‖ * r ^ 3) * ‖x - z‖ := hrem
    _ ≤ ((K : ℝ) * ‖B‖) * ‖x - z‖ :=
      mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = _ := by ring

/-- Direct quartic approximation: one residual and one coefficient bound give
an exact root with an explicit error. No discretization of the disc is used. -/
theorem exists_quartic_root (A B C D E : ℂ) (r : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hB : B ≠ 0) (hK : K < 1)
    (hbound : 2 * ‖C‖ * r + 3 * ‖D‖ * r ^ 2 + 4 * ‖E‖ * r ^ 3 ≤
      (K : ℝ) * ‖B‖)
    (hres : ‖A / B‖ ≤ (1 - (K : ℝ)) * r) :
    ∃ u : ℂ, ‖u‖ ≤ r ∧ A + B * u + C * u ^ 2 + D * u ^ 3 + E * u ^ 4 = 0 ∧
      ‖u‖ ≤ ‖A / B‖ / (1 - (K : ℝ)) := by
  let Q : ℂ → ℂ := fun u => A + B * u + C * u ^ 2 + D * u ^ 3 + E * u ^ 4
  have hLip := quartic_newton_lipschitz A B C D E r K hB hbound
  obtain ⟨u, hu, hzero⟩ := exists_root_of_newton_contraction Q 0 B r K hr hB hK hLip
    (by simpa [Q] using hres)
  refine ⟨u, by simpa using hu, hzero, ?_⟩
  simpa [Q] using root_error_of_newton_contraction Q 0 B u r K hr hK hLip hu hzero

#print axioms quartic_newton_lipschitz
#print axioms exists_quartic_root

end CatalanCore.Uniform.Root.G239.Curve
