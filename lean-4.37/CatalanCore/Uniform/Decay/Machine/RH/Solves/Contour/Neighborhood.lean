module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem ball_not_cobounded (z : ℂ) (r : ℝ) : ball z r ∉ cobounded ℂ := by
  intro h
  have hh := inter_mem h (isBounded_def.mp (isBounded_ball (x := z) (r := r)))
  exact Filter.empty_notMem (cobounded ℂ) (by simpa only [inter_compl_self] using hh)

theorem bounded_ball_subset {z : ℂ} {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    ∃ U : Set ℂ, z ∈ U ∧ IsOpen U ∧ U ⊆ O ∧ U ∉ cobounded ℂ := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hO
  exact ⟨ball z r,mem_ball_self hr,isOpen_ball,hs,ball_not_cobounded z r⟩

theorem stable_membership {O : Set ℂ} (hO : IsOpen O) (z : ℂ) (hfront : z ∉ frontier O) :
    ∀ᶠ w in 𝓝 z, w ∈ O ↔ z ∈ O := by
  by_cases hm : z ∈ O
  · filter_upwards [hO.mem_nhds hm] with w hw
    exact iff_of_true hw hm
  · have hnc : z ∉ closure O := by
      intro hcl
      apply hfront
      rw [frontier,hO.interior_eq]
      exact ⟨hcl,hm⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnc] with w hw
    exact iff_of_false (fun hh => hw (subset_closure hh)) hm

theorem lensPhase_continuousAt_upper {P : Parameters} (C : Curve P) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt C.lensPhase z := by
  have hg : ContinuousAt (fun w => (C.g 1 w-C.g 0 w).re) z := by
    simpa only [Function.comp_def,Pi.sub_def] using Complex.continuous_re.continuousAt.comp
      ((C.g_deriv 1 z hz).continuousAt.sub (C.g_deriv 0 z hz).continuousAt)
  have hq := (z₂_analyticAt_nonreal (ne_of_gt hz)).continuousAt.norm.log (norm_ne_zero_iff.mpr (Beta.z₂_ne_zero z))
  unfold Curve.lensPhase
  simpa only [Pi.add_def,Pi.mul_def] using hg.add (continuousAt_const.mul hq)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


