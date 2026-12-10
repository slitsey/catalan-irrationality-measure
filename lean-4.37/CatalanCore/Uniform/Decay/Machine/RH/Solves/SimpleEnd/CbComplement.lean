module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CbPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhaseReal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.InverseCoordinate

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

structure CbInversePoint {P : Parameters} {C : Curve P} {E : EndpointPhases C 1}
    (B : EndDisc E) (g : ℂ → ℂ) (xL : ℝ) (w : ℂ) : Prop where
  analytic : AnalyticAt ℂ g w
  right_inverse : E.f (g w) = w
  in_disc : g w ∈ ball (C.cb : ℂ) B.radius
  left_bound : xL < (g w).re
  zero_bound : (g w).re < 0
  phase_re : 0 < (g w).im → (AiryProof.phase (E.f (g w))).re = (P.n0 : ℝ)/2*C.lensPhase (g w)

theorem EndDisc.cb_complement_negative {P : Parameters} {C : Curve P} {E : EndpointPhases C 1}
    (B : EndDisc E) (hP : Admissible P) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ) :
    ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), 0 < z.im → z ∉ D.left → (AiryProof.phase (E.f z)).re < 0 := by
  obtain ⟨xL,hxL,htrace,_,_⟩ := hD.left_trace
  have hxLcb : xL < C.cb := by linarith [C.order.1,C.order.2.1]
  obtain ⟨g,hg,hg0,hfg,hgf⟩ := analytic_inverse_germ E.f_germ E.f_centre E.f_derivative
  change g 0 = (C.cb : ℂ) at hg0
  change ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), g (E.f z) = z at hgf
  have hf0cb : E.f (C.cb : ℂ) = 0 := E.f_centre
  have hgt : Tendsto g (𝓝 (0 : ℂ)) (𝓝 (C.cb : ℂ)) := by
    simpa only [hg0] using hg.continuousAt.tendsto
  have hN : ∀ᶠ w : ℂ in 𝓝 0, CbInversePoint B g xL w := by
    have hre := Complex.continuous_re.tendsto (C.cb : ℂ)
    filter_upwards [hg.eventually_analyticAt,hfg,
      hgt.eventually (ball_mem_nhds (C.cb : ℂ) B.radius_pos),
      hgt.eventually (hre.eventually (lt_mem_nhds hxLcb)),
      hgt.eventually (hre.eventually (gt_mem_nhds C.order.2.2.1)),
      hgt.eventually B.cb_phase_real] with w hga hfa hwB hwL hw0 hwphase
    exact ⟨hga,hfa,hwB,hwL,hw0,hwphase⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
  have hgOn : ContinuousOn g (ball (0 : ℂ) r) :=
    fun w hw => (hsub hw).analytic.continuousAt.continuousWithinAt
  have hreal (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) (him : w.im = 0) (hre : 0 < w.re) : g w ∈ D.left := by
    have hp := hsub hw
    have hgi : (g w).im = 0 := B.phaseDisc.preimage_real hp.in_disc
      (by rw [hp.right_inverse]; exact him)
    have hgr : ((g w).re : ℂ) = g w := by apply Complex.ext <;> simp [hgi]
    have hleft : (g w).re < C.cb := by
      by_contra hn
      have hle : C.cb ≤ (g w).re := le_of_not_gt hn
      have hne : (g w).re ≠ C.cb := by
        intro he
        have heC : g w = (C.cb : ℂ) := by apply Complex.ext <;> simp [he,hgi]
        have hf0 := hp.right_inverse
        rw [heC,hf0cb] at hf0
        rw [← hf0] at hre
        simpa using hre
      have hband : (g w).re ∈ C.interval 3 := by
        change C.cb < (g w).re ∧ (g w).re < C.s₁
        exact ⟨lt_of_le_of_ne hle (Ne.symm hne),hp.zero_bound.trans C.order.2.2.2.1⟩
      have hfneg := (B.phases (g w) hp.in_disc).real_axes.2.1 hband
      rw [hgr,hp.right_inverse] at hfneg
      linarith
    have hm := (htrace (g w).re).mpr ⟨hp.left_bound,hleft⟩
    exact hgr ▸ hm
  have havoid : ∀ w ∈ polarRegion r (-Real.pi/3) 0, g w ∉ frontier D.left := by
    intro w hw hfront
    have hp := hsub (polarRegion_subset_ball _ _ _ hw)
    obtain ⟨hwre,hwim,hwphase⟩ := lower_polar_properties hw
    by_cases hneg : w.im < 0
    · have hgi : 0 < (g w).im := B.phaseDisc.preimage_lower rfl hp.in_disc
        (by rw [hp.right_inverse]; exact hneg)
      have hn := hD.left_sign (g w) hfront hgi
      have hnegative : (AiryProof.phase (E.f (g w))).re < 0 := by
        rw [hp.phase_re hgi]
        exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hP.1) (by norm_num)) hn
      rw [hp.right_inverse] at hnegative
      linarith
    · have hwi : w.im = 0 := le_antisymm hwim (le_of_not_gt hneg)
      have hmem := hreal w (polarRegion_subset_ball _ _ _ hw) hwi hwre
      rw [frontier,hD.open_left.interior_eq] at hfront
      exact hfront.2 hmem
  let w : ℂ := (r/2 : ℝ)
  have hwpos : 0 < r/2 := half_pos hr
  have hwarg : w.arg = 0 := Complex.arg_ofReal_of_nonneg hwpos.le
  have hw : w ∈ polarRegion r (-Real.pi/3) 0 := by
    apply mem_polarRegion
    · exact Complex.ofReal_ne_zero.mpr hwpos.ne'
    · change ‖((r/2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real,Real.norm_of_nonneg hwpos.le]
      exact half_lt_self hr
    · rw [hwarg]; linarith [Real.pi_pos]
    · rw [hwarg]
  have hwU : g w ∈ D.left := hreal w (polarRegion_subset_ball _ _ _ hw)
    (by simp [w]) (by simpa [w] using hwpos)
  have hcontain := polar_image_subset_open hgOn hD.open_left
    (show (g '' polarRegion r (-Real.pi/3) 0 ∩ D.left).Nonempty from ⟨g w,⟨w,hw,rfl⟩,hwU⟩) havoid
  have hfball : ∀ᶠ z : ℂ in 𝓝 (C.cb : ℂ), E.f z ∈ ball (0 : ℂ) r := by
    apply E.f_germ.continuousAt.eventually
    change ball (0 : ℂ) r ∈ 𝓝 (E.f (C.cb : ℂ))
    rw [hf0cb]
    exact ball_mem_nhds (0 : ℂ) hr
  filter_upwards [hfball,hgf,ball_mem_nhds (C.cb : ℂ) B.radius_pos] with z hzF hzG hzB him ho
  by_contra hn
  have hphase : 0 ≤ (AiryProof.phase (E.f z)).re := le_of_not_gt hn
  have hfneg := (B.phases z hzB).f_side him
  change (E.f z).im < 0 at hfneg
  have hf0 : E.f z ≠ 0 := by intro h; simp [h] at hfneg
  have hfpol := mem_polarRegion hf0
    (by simpa only [mem_ball,dist_zero_right] using hzF)
    (phase_nonneg_lower_angle hfneg hphase) (Complex.arg_neg_iff.mpr hfneg).le
  exact ho (hzG ▸ hcontain ⟨E.f z,hfpol,rfl⟩)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
