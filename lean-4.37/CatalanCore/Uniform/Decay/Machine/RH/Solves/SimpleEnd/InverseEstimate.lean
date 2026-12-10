module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix
open scoped Matrix.Norms.Operator

theorem matrix_inverse_estimate {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ A B : Mat,
      IsUnit A → IsUnit B → ‖B⁻¹‖ ≤ M → ‖A-B‖ < δ →
      ‖A⁻¹-B⁻¹‖ ≤ L*‖A-B‖ := by
  obtain ⟨C,hC⟩ := (NormedRing.inverse_one_sub_norm (R := Mat)).bound
  have hCb : ∀ᶠ t : Mat in 𝓝 0, ‖(1-t)⁻¹‖ ≤ max C 0 := by
    filter_upwards [hC] with t ht
    have ht' : ‖(1-t)⁻¹‖ ≤ C := by
      simpa only [Matrix.nonsing_inv_eq_ringInverse,norm_one,mul_one] using ht
    exact ht'.trans (le_max_left _ _)
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hCb
  let δ := s/(M+1)
  let L := max C 0*M*M+1
  have hδ : 0 < δ := div_pos hs (by linarith)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨δ,hδ,L,hL,?_⟩
  intro A B hAu hBu hBi hAB
  let t := B⁻¹*(B-A)
  have ht : ‖t‖ < s := by
    calc
      ‖t‖ ≤ ‖B⁻¹‖*‖B-A‖ := norm_mul_le _ _
      _ ≤ M*‖A-B‖ := by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hBi (norm_nonneg _)
      _ ≤ M*δ := mul_le_mul_of_nonneg_left hAB.le hM
      _ < (M+1)*δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = s := by dsimp [δ]; field_simp
  have hfac : B*(1-t) = A := by
    dsimp [t]
    calc
      _ = B-(B*B⁻¹)*(B-A) := by noncomm_ring
      _ = A := by rw [Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hBu)]; noncomm_ring
  have hAi : ‖A⁻¹‖ ≤ max C 0*M := by
    rw [← hfac,Matrix.mul_inv_rev]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hsub (by simpa only [mem_ball,dist_zero_right] using ht)) hBi
        (norm_nonneg _) (le_max_right _ _))
  rw [Matrix.inv_sub_inv (iff_of_true hAu hBu)]
  have hn := (norm_mul_le (A⁻¹*(B-A)) B⁻¹).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le A⁻¹ (B-A)) (norm_nonneg _))
  rw [norm_sub_rev] at hn
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_right hAi (norm_nonneg (A-B))) hBi (norm_nonneg _) (by positivity)
  exact hn.trans (hb.trans (by dsimp [L]; nlinarith [norm_nonneg (A-B)]))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
