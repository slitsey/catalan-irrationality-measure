module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.UniformCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.PolynomialBound

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Metric

theorem zero_primitive_uniform_bound (T : NNReal) (hT : 0 < (T : ℝ)) (hT1 : T ≤ 1) :
    ∃ A > (0 : ℝ), ∀ B Q : ℕ, 1 ≤ B → ∀ z : ℂ, ‖z‖ ≤ (T : ℝ) / 4 → z.im ≠ 0 →
      ‖primitive (zeroDensity ((T : ℝ) / 2) B Q) z‖ ≤
        A * (zeroPolynomialLipschitz B Q T : ℝ) := by
  have hR : 0 < (T : ℝ) / 2 := half_pos hT
  obtain ⟨A, hA, hbound⟩ := uniform_zero_intervalCauchy hR
  let d : ℝ := ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖
  refine ⟨(d + 1) * A, by dsimp [d]; positivity, ?_⟩
  intro B Q hB z hz him
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (T : ℝ) := by simpa using hT
  have hsource : ∀ t ∈ Icc (0 : ℝ) ((T : ℝ) / 2), (t : ℂ) ∈ ball (0 : ℂ) (T : ℝ) := by
    intro t ht
    simp only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hzT : z ∈ ball (0 : ℂ) (T : ℝ) := by
    simp only [mem_ball, dist_zero_right]; linarith
  have hf0 : zeroPolynomial B Q 0 = 0 := by
    simp [zeroPolynomial, Nat.ne_of_gt (by omega : 0 < B)]
  have hc := hbound isOpen_ball h0 hsource
    (fun w _ => zeroPolynomial_analytic B Q w) hf0
    (zeroPolynomial_lipschitz (by omega : 0 < B) T hT1) z hzT (by linarith) him
  unfold primitive zeroDensity
  rw [cauchy_indicator_segment _ hR.le, norm_mul]
  change d * ‖Beta.intervalCauchy (zeroPolynomial B Q) 0 ((T : ℝ) / 2) z‖ ≤ _
  calc
    _ ≤ d * (A * (zeroPolynomialLipschitz B Q T : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ ≤ (d + 1) * A * (zeroPolynomialLipschitz B Q T : ℝ) := by
      have hL := (zeroPolynomialLipschitz B Q T).coe_nonneg
      nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
