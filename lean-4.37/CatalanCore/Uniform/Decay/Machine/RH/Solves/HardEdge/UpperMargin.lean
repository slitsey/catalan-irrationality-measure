module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootOrientation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ChartDomain
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Collars

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem CurveData.root_re_pos_real_gap {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {x : ℝ} (hx : (x : ℂ) ∈ X.U) (hgap : -1 < x)
    (hHpos : 0 < (X.H x).re) : 0 < (phaseRoot X.H x).re := by
  have hsym := X.coefficient_reflection (x : ℂ) hx
  have hi := congrArg Complex.im hsym
  have hHi : (X.H x).im = 0 := by simp at hi; linarith
  have hs : 0 < (((x : ℂ) + 1) ^ (1 / 2 : ℂ)).re :=
    (principal_half_re_pos_iff _).mpr (Or.inl (by simpa using (show 0 < x + 1 by linarith)))
  have he : (phaseRoot X.H x).re = (((x : ℂ) + 1) ^ (1 / 2 : ℂ)).re * (X.H x).re / 4 := by
    simp [phaseRoot, Complex.div_re, Complex.mul_re, hHi]
  rw [he]
  positivity

/-- A collar removes the zero-phase band boundary from the unopened compact region. -/
theorem CurveData.unopened_root_margin {P : Parameters} {C : Curve P} {D : Lenses} {δ : ℝ}
    (X : CurveData C D) (hD : D.Adapted C δ) {U : Set ℂ} (hUX : U ⊆ X.domain)
    (hHpos : ∀ z ∈ U, 0 < (X.H z).re) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ U \ marked C) :
    ∃ c > (0 : ℝ), ∀ z ∈ K, 0 < z.im → z ∉ D.rowLeft → c ≤ (phaseRoot X.H z).re := by
  let A := K ∩ {z : ℂ | 0 ≤ z.im}
  have hA : IsCompact A := hK.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hAU : A ⊆ X.U := fun z hz => X.domain_subset (hUX (hKU hz.1).1)
  have hroot : ContinuousOn (phaseRoot X.H) A := by
    have hr : ContinuousOn (fun z : ℂ => (z + 1) ^ (1 / 2 : ℂ)) A :=
      continuousOn_half_power_upper.comp (continuousOn_id.add continuousOn_const) (fun z hz => by simpa using hz.2)
    exact (hr.mul (fun z hz => (X.analytic z (hAU hz)).2.1.continuousAt.continuousWithinAt)).div_const 4
  obtain ⟨c, hc, hb⟩ := unopened_phase_margin hA (Complex.continuous_re.comp_continuousOn hroot) (U := D.rowLeft) (by
    intro z hz
    have hzU := (hKU hz.1.1).1
    have hzX := hUX hzU
    have hnonneg : 0 ≤ z.im := hz.1.2
    rcases eq_or_lt_of_le hnonneg with heq | hpos
    · have him : z.im = 0 := heq.symm
      have hzreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using him.symm)
      have hxm : z.re ≠ -1 := by
        intro hm
        exact (hKU hz.1.1).2 (by rw [← hzreal, hm]; simp [marked])
      rcases lt_or_gt_of_ne hxm with hleft | hright
      · obtain ⟨r, hr, hcollar⟩ := hD.rowLeft_collar z.re ⟨by simpa using hzX.2.1, hleft⟩
        exact False.elim (collar_excludes_unopened_closure hr hcollar (by simpa only [hzreal] using hz.2))
      · rw [← hzreal]
        exact X.root_re_pos_real_gap (by simpa only [hzreal] using hAU hz.1) hright
          (by simpa only [hzreal] using hHpos z hzU)
    · exact X.root_re_pos_upper (hAU hz.1) hpos)
  exact ⟨c, hc, fun z hz him hout => hb z ⟨hz, him.le⟩ him hout⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
