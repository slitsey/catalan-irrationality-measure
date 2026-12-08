module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.DeckClock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseJump

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- Nonreal parameters of the regular clock chart project off the support arc
near the tip. Compact separation excludes a distant part of the arc. -/
theorem clock_upper_sector_off_arc (L : AnalyticLeg) {ξ η : ℝ} (hη : η ≠ 0)
    {W : ℂ → ℂ} (C : ClockedLift L ξ η W) (hv0 : C.v 0 = I) (hvd : deriv C.v 0 ≠ 0)
    (hdeck : ∀ᶠ ζ in 𝓝 (0 : ℂ), deck (C.v ζ) = C.v (-ζ)) :
    ∃ δ > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ < δ → 0 < ζ.im → projection ξ η (C.v ζ) ∉ L.range := by
  have h0W : (0 : ℂ) ∈ L.W := by simpa using L.Icc_subset 0 (by norm_num)
  have hva := (C.v_hol.differentiableAt (L.isOpen_W.mem_nhds h0W)).hasDerivAt
  have hvas := (C.v_hol.analyticOnNhd L.isOpen_W 0 h0W).hasStrictDerivAt
  let g := hvas.localInverse C.v (deriv C.v 0) 0 hvd
  have hleft : ∀ᶠ ζ in 𝓝 (0 : ℂ), g (C.v ζ) = ζ := hvas.eventually_left_inverse hvd
  obtain ⟨r,hr,hgood⟩ := Metric.mem_nhds_iff.mp (hleft.and hdeck)
  have hinj : InjOn C.v (ball (0 : ℂ) r) := by
    intro ζ hζ ω hω he
    have hh := congrArg g he
    rw [(hgood hζ).1,(hgood hω).1] at hh
    exact hh
  let ε := min (r/2) (1/2 : ℝ)
  have hε : 0 < ε := lt_min (half_pos hr) (by norm_num)
  obtain ⟨ρ,hρ,hsep⟩ := closed_leg_separation L (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hε
  have hcv : ContinuousAt C.v 0 := hva.continuousAt
  have hP : ContinuousAt (fun ζ => projection ξ η (C.v ζ)) 0 := by
    have hi : C.v 0 ∈ upper := by simp [hv0,upper]
    exact (differentiableAt_projection ξ η hi).continuousAt.comp (f := C.v) (x := 0) hcv
  have hP0 : projection ξ η (C.v 0) = L.γ 0 := C.project 0 h0W
  have hp : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖projection ξ η (C.v ζ)-L.γ 0‖ < ρ := by
    have hh := hP.tendsto.eventually (ball_mem_nhds (projection ξ η (C.v 0)) hρ)
    simpa only [mem_ball,dist_eq_norm,hP0] using hh
  have hu : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.v ζ ∈ upper :=
    hcv.preimage_mem_nhds (upper_open.mem_nhds (by simp [hv0,upper]))
  have hb : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ ball (0 : ℂ) r := ball_mem_nhds (0 : ℂ) hr
  obtain ⟨δ,hδ,hδgood⟩ := Metric.mem_nhds_iff.mp (hb.and (hp.and hu))
  refine ⟨δ,hδ,fun ζ hζ hi hm => ?_⟩
  have hζball : ζ ∈ ball (0 : ℂ) δ := by simpa only [mem_ball,dist_zero_right] using hζ
  have hh := hδgood hζball
  obtain ⟨s,hs,he⟩ := hm
  change L.γ (s : ℂ) = projection ξ η (C.v ζ) at he
  have hsε : |s| < ε := by
    by_contra hn
    have hsρ := hsep s hs (by simpa only [sub_zero] using le_of_not_gt hn)
    simp only [ofReal_zero] at hsρ
    rw [he] at hsρ
    exact (not_lt_of_ge hsρ) hh.2.1
  have hsr : |s| < r := lt_of_lt_of_le hsε ((min_le_left _ _).trans (by linarith))
  have hs1 : s < 1 := lt_of_le_of_lt (le_abs_self s) (lt_of_lt_of_le hsε (min_le_right _ _)) |>.trans (by norm_num)
  have hsball : (s : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hsr
  have hsnball : -(s : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs] using hsr
  have hvs : C.v (s : ℂ) ∈ upper := by
    rcases eq_or_lt_of_le hs.1 with he | he
    · subst s; simpa [hv0,upper]
    · exact C.v_upper s ⟨he,hs1⟩
  have hproj : projection ξ η (C.v ζ) = projection ξ η (C.v (s : ℂ)) :=
    he.symm.trans (C.project _ (L.Icc_subset s hs)).symm
  rcases projection_fiber hη hh.2.2 hvs hproj with heq | heq
  · have heq' := hinj hh.1 hsball heq
    have hzi := congrArg Complex.im heq'
    simp only [ofReal_im] at hzi
    linarith
  · rw [(hgood hsball).2] at heq
    have heq' := hinj hh.1 hsnball heq
    have hzi := congrArg Complex.im heq'
    simp only [neg_im,ofReal_im,neg_zero] at hzi
    linarith

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.clock_upper_sector_off_arc
