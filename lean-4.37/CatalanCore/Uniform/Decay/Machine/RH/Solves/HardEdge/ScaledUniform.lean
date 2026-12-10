module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScaledMatching

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

/-- Coordinate conjugation preserves the uniform edge matching limit when its two gauges are bounded. -/
theorem normalizedScaledBlock_uniform {α : Type*} (m : ℕ → ℂ) (w : α → ℂ) (opened : α → Bool)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hm : ∀ n ≥ 1, m n ≠ 0) (hw : ∀ a, w a ≠ 0)
    (hgauge : ∀ a, ‖scaleDiag (w a)‖ * ‖scaleDiag (w a)⁻¹‖ ≤ B)
    (hphase : ∀ n ≥ 1, ∀ a, opened a = false → c * n ≤ (m n * w a).re)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a,
      ‖normalizedScaledBlock (opened a) (m n) (w a) - scaledMatchingConstant (w a)‖ ≤ ε := by
  have hδ : 0 < ε / (B + 1) := by positivity
  have hbase := normalizedBlock_uniform (fun n a => m n * w a) opened hc
    (fun n hn a => mul_ne_zero (hm n hn) (hw a)) hphase (ε / (B + 1)) hδ
  filter_upwards [hbase, eventually_ge_atTop 1] with n hn hn1
  intro a
  have he : normalizedScaledBlock (opened a) (m n) (w a) - scaledMatchingConstant (w a) =
      scaleDiag (w a) * (normalizedBlock (opened a) (m n * w a) - matchingConstant) * scaleDiag (w a)⁻¹ := by
    rw [normalizedScaledBlock_eq (hm n hn1) (hw a)]
    dsimp [scaledMatchingConstant]
    noncomm_ring
  rw [he]
  calc
    _ ≤ (‖scaleDiag (w a)‖ * ‖normalizedBlock (opened a) (m n * w a) - matchingConstant‖) * ‖scaleDiag (w a)⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖scaleDiag (w a)‖ * ‖scaleDiag (w a)⁻¹‖) * ‖normalizedBlock (opened a) (m n * w a) - matchingConstant‖ := by ring
    _ ≤ B * (ε / (B + 1)) := mul_le_mul (hgauge a) (hn a) (norm_nonneg _) hB
    _ = (B * ε) / (B + 1) := by ring
    _ ≤ ε := (div_le_iff₀ (by positivity : 0 < B + 1)).mpr (by nlinarith)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
