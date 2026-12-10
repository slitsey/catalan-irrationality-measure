module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneConverse

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem OneFrame.left_gauge {U : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F H : ℂ → Mat}
    (hF : OneFrame U p t k F) (hH : AnalyticOnNhd ℂ H U)
    (hHu : ∀ z ∈ U, IsUnit (H z)) : OneFrame U p t k (fun z => H z * F z) := by
  refine ⟨hF.open_set, hF.regular, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz him
    exact (hHu z hz).mul (hF.unit z hz him)
  · intro z hz
    have hopen : IsOpen {w : ℂ | w ∈ U ∧ w.im ≠ 0} :=
      hF.open_set.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
    exact ((hH z hz.1).mul (hF.holo.analyticAt (hopen.mem_nhds hz))).differentiableAt.differentiableWithinAt
  · intro x hx hx1
    obtain ⟨G, hG, hGu, he⟩ := hF.germ x hx hx1
    refine ⟨fun z => H z * G z, (hH x hx).mul hG, (hHu x hx).mul hGu, ?_⟩
    filter_upwards [he] with z hz
    constructor
    · intro him
      rw [hz.1 him]
    · intro him
      rw [Matrix.mul_assoc, hz.2 him]
  · intro h1
    obtain ⟨B, hB⟩ := hF.bound h1
    have hHN : ∀ᶠ z in 𝓝 (1 : ℂ), ‖H z‖ < ‖H 1‖ + 1 :=
      (hH 1 h1).continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
    refine ⟨(‖H 1‖ + 1) * max B 0, ?_⟩
    filter_upwards [hB, hHN] with z hzB hzH him
    exact (norm_mul_le _ _).trans (mul_le_mul hzH.le ((hzB him).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
  · intro h1 ε hε
    let B : ℝ := ‖(H 1)⁻¹‖ + 1
    have hB : 0 < B := by dsimp [B]; positivity
    have hHiN : ∀ᶠ z in 𝓝 (1 : ℂ), ‖(H z)⁻¹‖ < B :=
      (analyticAt_matrix_inv (hH 1 h1) (hHu 1 h1)).continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hHiN, hF.inverse_subpole h1 (ε / B) (div_pos hε hB)] with z hzH hzF him
    rw [Matrix.mul_inv_rev, ← Matrix.smul_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hzF him) hzH.le (norm_nonneg _) (div_nonneg hε.le hB.le)).trans (by rw [div_mul_cancel₀ ε hB.ne']))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
