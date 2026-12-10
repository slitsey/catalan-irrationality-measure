module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CoreUniform

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem triangular_remainder_norm (a b : ℂ) :
    ‖(Matrix.single 0 1 a + Matrix.single 2 1 b : Mat)‖ ≤ 4 * (‖a‖ + ‖b‖) := by
  apply LimitProof.matrix_norm_le (by positivity : 0 ≤ ‖a‖ + ‖b‖)
  intro r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.single_apply]
  all_goals positivity

/-- A uniformly small right factor preserves a uniformly bounded matching limit. -/
theorem uniform_mul_one_add {α : Type*} (A M R : ℕ → α → Mat) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ n a, ‖M n a‖ ≤ B)
    (hA : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, ‖A n a - M n a‖ ≤ ε)
    (hR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, ‖R n a‖ ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, ‖A n a * (1 + R n a) - M n a‖ ≤ ε := by
  let δ := min 1 (ε / (B + 2))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : (B + 2) * δ ≤ ε := by
    have h := min_le_right (1 : ℝ) (ε / (B + 2))
    exact (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ B + 2)).trans_eq
      (by field_simp)
  filter_upwards [hA δ hδ, hR δ hδ] with n hn hr
  intro a
  have hAn : ‖A n a‖ ≤ B + 1 := by
    calc
      _ = ‖(A n a - M n a) + M n a‖ := by congr 1; abel
      _ ≤ ‖A n a - M n a‖ + ‖M n a‖ := norm_add_le _ _
      _ ≤ δ + B := add_le_add (hn a) (hM n a)
      _ ≤ _ := by linarith
  have he : A n a * (1 + R n a) - M n a = (A n a - M n a) + A n a * R n a := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖A n a - M n a‖ + ‖A n a * R n a‖ := norm_add_le _ _
    _ ≤ δ + (B + 1) * δ := add_le_add (hn a)
      ((norm_mul_le _ _).trans (mul_le_mul hAn (hr a) (norm_nonneg _) (by linarith)))
    _ = (B + 2) * δ := by ring
    _ ≤ ε := hδε

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

