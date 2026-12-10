module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawExact

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

def rawFrame (H J : ℂ → Mat) (z : ℂ) : Mat :=
  if 0 ≤ z.im then H z else H z * (J z)⁻¹

theorem matrix_inverse_unit {A : Mat} (hA : IsUnit A) : IsUnit A⁻¹ := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_nonsing_inv]
  simpa only [Ring.inverse_eq_inv] using ((Matrix.isUnit_iff_isUnit_det _).mp hA).inv

set_option maxHeartbeats 600000 in
theorem rawFrame_exact {U : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {H J : ℂ → Mat}
    (hU : IsOpen U) (hregular : (-1 : ℂ) ∉ U ∧ (0 : ℂ) ∉ U ∧ (1 : ℂ) ∉ U)
    (hH : AnalyticOnNhd ℂ H U) (hJ : AnalyticOnNhd ℂ J U)
    (hHu : ∀ z ∈ U, IsUnit (H z)) (hJu : ∀ z ∈ U, IsUnit (J z))
    (hjump : ∀ x : ℝ, (x : ℂ) ∈ U →
      ∀ᶠ z in 𝓝 (x : ℂ), J z = Beta.jump p t k x z) :
    ExactFrame U p t k (rawFrame H J) := by
  refine ⟨hU, hregular, ?_, ?_, ?_⟩
  · intro z hz _
    unfold rawFrame
    split_ifs
    · exact hHu z hz
    · exact (hHu z hz).mul (matrix_inverse_unit (hJu z hz))
  · intro z hz
    by_cases him : 0 < z.im
    · have he : rawFrame H J =ᶠ[𝓝 z] H := by
        filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds him] with w hw
        simp [rawFrame, hw.le]
      exact ((hH z hz.1).congr he.symm).differentiableAt.differentiableWithinAt
    · have him' : z.im < 0 := lt_of_le_of_ne (le_of_not_gt him) hz.2
      have he : rawFrame H J =ᶠ[𝓝 z] (fun w => H w * (J w)⁻¹) := by
        filter_upwards [isOpen_lt Complex.continuous_im continuous_const |>.mem_nhds him'] with w hw
        simp [rawFrame, not_le.mpr hw]
      exact (((hH z hz.1).mul (analyticAt_matrix_inv (hJ z hz.1) (hJu z hz.1))).congr he.symm).differentiableAt.differentiableWithinAt
  · intro x hx
    refine ⟨H, hH x hx, hHu x hx, ?_⟩
    filter_upwards [hU.mem_nhds hx, hjump x hx] with z hz hmatch
    constructor
    · intro him; simp [rawFrame, him.le]
    · intro him
      simp only [rawFrame, not_le.mpr him, if_false]
      rw [← hmatch, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul (J z) ((Matrix.isUnit_iff_isUnit_det _).mp (hJu z hz)), Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
