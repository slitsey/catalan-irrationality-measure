module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroConverse

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

/-- An invertible analytic left gauge preserves the exact zero-frame correspondence. -/
theorem ZeroFrame.left_gauge {U : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F H : ℂ → Mat}
    (hF : ZeroFrame U p t k F) (hH : AnalyticOnNhd ℂ H U)
    (hHu : ∀ z ∈ U, IsUnit (H z)) : ZeroFrame U p t k (fun z => H z * F z) := by
  refine ⟨hF.open_set, hF.regular, ?_, ?_, ?_, ?_⟩
  · intro z hz him
    exact (hHu z hz).mul (hF.unit z hz him)
  · intro z hz
    have hopen : IsOpen {w : ℂ | w ∈ U ∧ w.im ≠ 0} :=
      hF.open_set.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
    exact ((hH z hz.1).mul (hF.holo.analyticAt (hopen.mem_nhds hz))).differentiableAt.differentiableWithinAt
  · intro x hx hx0
    obtain ⟨G, hG, hGu, he⟩ := hF.germ x hx hx0
    refine ⟨fun z => H z * G z, (hH x hx).mul hG, (hHu x hx).mul hGu, ?_⟩
    filter_upwards [he] with z hz
    constructor
    · intro him
      rw [hz.1 him]
    · intro him
      rw [Matrix.mul_assoc, hz.2 him]
  · intro h0
    obtain ⟨B, hB⟩ := hF.bound h0
    have hH0 := hH 0 h0
    have hHi0 := analyticAt_matrix_inv hH0 (hHu 0 h0)
    have hHN : ∀ᶠ z in 𝓝 (0 : ℂ), ‖H z‖ < ‖H 0‖ + 1 :=
      hH0.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
    have hHiN : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(H z)⁻¹‖ < ‖(H 0)⁻¹‖ + 1 :=
      hHi0.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
    let C : ℝ := max ‖H 0‖ ‖(H 0)⁻¹‖ + 1
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C * max B 0, ?_⟩
    filter_upwards [hB, hHN, hHiN] with z hzB hzH hzHi him
    have hHle : ‖H z‖ ≤ C := by dsimp [C]; linarith [le_max_left ‖H 0‖ ‖(H 0)⁻¹‖]
    have hHile : ‖(H z)⁻¹‖ ≤ C := by dsimp [C]; linarith [le_max_right ‖H 0‖ ‖(H 0)⁻¹‖]
    constructor
    · exact (norm_mul_le _ _).trans (mul_le_mul hHle ((hzB him).1.trans (le_max_left _ _)) (norm_nonneg _) hC0)
    · rw [Matrix.mul_inv_rev]
      calc
        _ ≤ ‖(F z)⁻¹‖ * ‖(H z)⁻¹‖ := norm_mul_le _ _
        _ ≤ max B 0 * C := mul_le_mul ((hzB him).2.trans (le_max_left _ _)) hHile (norm_nonneg _) (by positivity)
        _ = _ := mul_comm _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
