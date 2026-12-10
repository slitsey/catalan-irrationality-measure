module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology MeasureTheory Function

/-- A removable endpoint value does not affect integrability along a finite segment. -/
theorem intervalIntegrable_of_right_limit {f : ℝ → ℂ} {c : ℂ}
    (hc : ContinuousOn f (Ioc (0 : ℝ) 1)) (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    IntervalIntegrable f volume 0 1 := by
  have hupdate : ContinuousOn (update f 0 c) (Icc (0 : ℝ) 1) := by
    rw [continuousOn_update_iff, Icc_sdiff_left]
    exact ⟨hc, fun _ => hlim.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩
  apply (hupdate.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)).congr_uIoo
  intro s hs
  rw [uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] at hs
  exact update_of_ne hs.1.ne' c f

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
