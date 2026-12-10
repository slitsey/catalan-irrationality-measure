module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric

namespace Solves

theorem sq_sq (z : ℂ) : Beta.sq z ^ 2 = z ^ 2 - 1 := by
  have h : ∀ w : ℂ, (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
    intro w
    simpa only [one_div, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow w (by norm_num : (2 : ℕ) ≠ 0)
  simp only [Beta.sq, mul_pow, h]
  ring

theorem z₁_mul_z₂ (z : ℂ) : Beta.z₁ z * Beta.z₂ z = 1 := by
  dsimp [Beta.z₁, Beta.z₂]
  calc
    _ = z ^ 2 - Beta.sq z ^ 2 := by ring
    _ = 1 := by rw [sq_sq]; ring

theorem z₂_ne_zero (z : ℂ) : Beta.z₂ z ≠ 0 := by
  intro h
  have heq := z₁_mul_z₂ z
  simp [h] at heq

theorem continuousWithinAt_log_upper {z : ℂ} (hz : z ≠ 0) :
    ContinuousWithinAt Complex.log {w : ℂ | 0 ≤ w.im} z := by
  by_cases hs : z ∈ Complex.slitPlane
  · exact (continuousAt_clog hs).continuousWithinAt
  · have h := hs
    simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : z.re < 0 := by
      apply lt_of_le_of_ne h.1
      intro hr
      apply hz
      exact Complex.ext hr h.2
    exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre h.2

theorem continuousOn_half_power_upper :
    ContinuousOn (fun z : ℂ => z ^ (1 / 2 : ℂ)) {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  by_cases hzero : z = 0
  · subst z
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp))
      (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)).continuousWithinAt
  · have hlog := continuousWithinAt_log_upper hzero
    have he : ContinuousWithinAt (fun w : ℂ => Complex.exp (Complex.log w * (1 / 2 : ℂ)))
        {w : ℂ | 0 ≤ w.im} z := by fun_prop
    exact he.congr_of_eventuallyEq ((cpow_eq_nhds hzero).filter_mono nhdsWithin_le_nhds)
      (Complex.cpow_def_of_ne_zero hzero _)

theorem continuousOn_sq_upper : ContinuousOn Beta.sq {z : ℂ | 0 ≤ z.im} := by
  unfold Beta.sq
  apply ContinuousOn.mul
  · apply continuousOn_half_power_upper.comp (continuousOn_id.sub continuousOn_const)
    intro z hz
    simpa using hz
  · apply continuousOn_half_power_upper.comp (continuousOn_id.add continuousOn_const)
    intro z hz
    simpa using hz

theorem continuousOn_z₂_upper : ContinuousOn Beta.z₂ {z : ℂ | 0 ≤ z.im} :=
  continuousOn_id.add continuousOn_sq_upper

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

