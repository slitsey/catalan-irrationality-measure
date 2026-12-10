module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Matrix Metric
open scoped Matrix.Norms.Operator

/-- One universal neighborhood of the identity controls all matrix inverses. -/
theorem inverse_identity_bound : ∃ r > (0 : ℝ), ∀ N : Mat, ‖N - 1‖ < r → ‖N⁻¹‖ ≤ 2 := by
  have hc : ContinuousAt (fun N : Mat => N⁻¹) 1 := by
    apply continuousAt_matrix_inv
    have hs : ContinuousAt (fun z : ℂ => z⁻¹) 1 := continuousAt_id.inv₀ (by norm_num)
    simpa only [Matrix.det_one, Ring.inverse_eq_inv'] using hs
  have hb : ∀ᶠ N : Mat in 𝓝 1, ‖N⁻¹‖ < 2 :=
    hc.norm.tendsto.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hb
  exact ⟨r, hr, fun N hN => (hball (by simpa only [Metric.mem_ball, dist_eq_norm] using hN)).le⟩

/-- Small relative error gives a uniform inverse bound using only the model inverse. -/
theorem inverse_relative_bound : ∃ r > (0 : ℝ), ∀ F M : Mat, IsUnit M →
    ‖M⁻¹‖ * ‖F - M‖ < r → ‖F⁻¹‖ ≤ 2 * ‖M⁻¹‖ := by
  obtain ⟨r, hr, hbound⟩ := inverse_identity_bound
  refine ⟨r, hr, ?_⟩
  intro F M hM hsmall
  let N := M⁻¹ * F
  have hMi := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have he : N - 1 = M⁻¹ * (F - M) := by
    dsimp [N]
    rw [mul_sub, hMi]
  have hclose : ‖N - 1‖ ≤ ‖M⁻¹‖ * ‖F - M‖ := by rw [he]; exact norm_mul_le _ _
  have hN : ‖N⁻¹‖ ≤ 2 := hbound N (hclose.trans_lt hsmall)
  obtain ⟨inst⟩ := hM.nonempty_invertible
  letI := inst
  have hi : F⁻¹ = N⁻¹ * M⁻¹ := by
    simp only [N, Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible, Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.mul_one]
  rw [hi]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))

/-- The inverse error is a product of the original error and the two inverse norms. -/
theorem inverse_difference_le {F M : Mat} (hF : IsUnit F) (hM : IsUnit M) :
    ‖F⁻¹ - M⁻¹‖ ≤ ‖F⁻¹‖ * ‖F - M‖ * ‖M⁻¹‖ := by
  have hFi := Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det _).mp hF)
  have hMi := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have h1 : (F⁻¹ * M) * M⁻¹ = F⁻¹ := by rw [Matrix.mul_assoc, hMi, Matrix.mul_one]
  have h2 : (F⁻¹ * F) * M⁻¹ = M⁻¹ := by rw [hFi, Matrix.one_mul]
  have he : F⁻¹ - M⁻¹ = F⁻¹ * (M - F) * M⁻¹ := by
    calc
      _ = (F⁻¹ * M) * M⁻¹ - (F⁻¹ * F) * M⁻¹ := by rw [h1, h2]
      _ = _ := by noncomm_ring
  rw [he]
  simpa only [norm_sub_rev] using
    (norm_mul_le (F⁻¹ * (M - F)) M⁻¹).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le F⁻¹ (M - F)) (norm_nonneg M⁻¹))

/-- A uniform matrix limit with bounded model inverses automatically gives the uniform inverse limit. -/
theorem uniform_inverse_limit {α : Type*} (F M : ℕ → α → Mat) {B : ℝ} (hB : 0 ≤ B)
    (hFu : ∀ᶠ n : ℕ in atTop, ∀ a, IsUnit (F n a))
    (hMu : ∀ n a, IsUnit (M n a)) (hMi : ∀ n a, ‖(M n a)⁻¹‖ ≤ B)
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a, ‖F n a - M n a‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a, ‖(F n a)⁻¹ - (M n a)⁻¹‖ ≤ ε := by
  obtain ⟨r, hr, hrelative⟩ := inverse_relative_bound
  intro ε hε
  let η := min (r / (2 * (B + 1))) (ε / (2 * (B + 1) ^ 2))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηr : η ≤ r / (2 * (B + 1)) := min_le_left _ _
  have hηε : η ≤ ε / (2 * (B + 1) ^ 2) := min_le_right _ _
  have hBr : B * η < r := by
    have hb : B * η ≤ B * (r / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hηr hB
    have hp : 0 < 2 * (B + 1) := by positivity
    have hs : B * (r / (2 * (B + 1))) < r := by
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      nlinarith [mul_nonneg hB hr.le]
    exact hb.trans_lt hs
  have hBε : 2 * B ^ 2 * η ≤ ε := by
    calc
      _ ≤ 2 * (B + 1) ^ 2 * η := by
        apply mul_le_mul_of_nonneg_right _ hη.le
        nlinarith
      _ ≤ ε := by
        simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 2 * (B + 1) ^ 2)).mp hηε
  filter_upwards [hFu, hlim η hη] with n hfn hln
  intro a
  have hMia := hMi n a
  have hsmall : ‖(M n a)⁻¹‖ * ‖F n a - M n a‖ < r :=
    (mul_le_mul hMia (hln a) (norm_nonneg _) hB).trans_lt hBr
  have hFinv := hrelative (F n a) (M n a) (hMu n a) hsmall
  calc
    _ ≤ ‖(F n a)⁻¹‖ * ‖F n a - M n a‖ * ‖(M n a)⁻¹‖ := inverse_difference_le (hfn a) (hMu n a)
    _ ≤ (2 * B) * η * B := by
      have hFiB : ‖(F n a)⁻¹‖ ≤ 2 * B := hFinv.trans (mul_le_mul_of_nonneg_left hMia (by norm_num))
      have hp := mul_le_mul hFiB (hln a) (norm_nonneg _) (by positivity : 0 ≤ 2 * B)
      exact mul_le_mul hp hMia (norm_nonneg _) (by positivity)
    _ = 2 * B ^ 2 * η := by ring
    _ ≤ ε := hBε

#print axioms uniform_inverse_limit
end CatalanCore.Uniform.Decay.Machine.RH.Solves




