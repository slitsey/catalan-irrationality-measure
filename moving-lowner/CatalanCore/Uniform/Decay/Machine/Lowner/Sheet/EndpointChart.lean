module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealLog

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric

theorem endpoint_chart (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (ha : 0 < (L.γ 0).im) (htan : (deriv L.γ 1).im < 0) :
    ∃ r > (0 : ℝ),
      (∀ τ ∈ ball (1 : ℂ) r, τ ∈ L.W ∧ L.γ τ - L.γ 0 ∈ slitPlane ∧
        (0 < τ.im → L.γ τ ∉ L.range ∧ L.γ τ - (J : ℂ) ∈ slitPlane)) ∧
      ∃ τ ∈ ball (1 : ℂ) r, 0 < τ.im ∧ ∃ x : ℝ, J < x ∧ L.γ τ = (x : ℂ) := by
  obtain ⟨g, hgc, hgJ, hleft, hright, hsign⟩ := endpoint_inverse_germ L hJ htan
  have hc : ContinuousAt L.γ (1 : ℂ) :=
    (L.hasStrictDerivAt (show (1 : ℝ) ∈ Icc 0 1 by norm_num)).hasDerivAt.continuousAt
  have hcre : Tendsto (fun τ : ℂ => (L.γ τ).re) (𝓝 (1 : ℂ)) (𝓝 J) := by
    have hh : ContinuousAt (fun τ : ℂ => (L.γ τ).re) (1 : ℂ) :=
      Complex.continuous_re.continuousAt.comp (f := L.γ) (x := (1 : ℂ)) hc
    simpa only [hJ, ofReal_re] using hh.tendsto
  have hslit : ∀ᶠ τ in 𝓝 (1 : ℂ), 0 < τ.im → L.γ τ - (J : ℂ) ∈ slitPlane := by
    filter_upwards [hleft, hcre.eventually hsign] with τ hl hs hτ
    by_contra hn
    have hcut : (L.γ τ).re ≤ J ∧ (L.γ τ).im = 0 := by
      simpa only [mem_slitPlane_iff, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
        not_or, not_lt, not_not, sub_nonpos] using hn
    have he : ((L.γ τ).re : ℂ) = L.γ τ := by
      apply Complex.ext <;> simp [hcut.2]
    rcases lt_or_eq_of_le hcut.1 with hx | hx
    · have hh := hs.2 hx
      rw [he, hl] at hh
      exact not_lt_of_gt hτ hh
    · have hh : τ = 1 := hl.symm.trans (by rw [← he, hx, hgJ])
      simpa only [hh, one_im, lt_self_iff_false] using hτ
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hleft
  obtain ⟨ρ, hρ, hsep⟩ := closed_leg_separation L (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show 0 < ε/2 by positivity)
  have hclose : ∀ᶠ τ in 𝓝 (1 : ℂ), ‖L.γ τ - L.γ 1‖ < ρ := by
    have hh : Tendsto (fun τ : ℂ => ‖L.γ τ - L.γ 1‖) (𝓝 (1 : ℂ)) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (Filter.Tendsto.sub hc (tendsto_const_nhds (x := L.γ 1))).norm
    exact hh.eventually (gt_mem_nhds hρ)
  have hoff : ∀ᶠ τ in 𝓝 (1 : ℂ), 0 < τ.im → L.γ τ ∉ L.range := by
    filter_upwards [ball_mem_nhds (1 : ℂ) hε, hclose] with τ hτ hnear hi
    rintro ⟨s, hs, hse⟩
    change L.γ (s : ℂ) = L.γ τ at hse
    have hsf : |s-1| < ε/2 := by
      by_contra hn
      have hh := hsep s hs (le_of_not_gt hn)
      rw [hse] at hh
      exact not_lt_of_ge hh hnear
    have hsball : (s : ℂ) ∈ ball (1 : ℂ) ε := by
      rw [mem_ball, dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      linarith
    have hsleft := he hsball
    have htleft := he hτ
    have heq : (s : ℂ) = τ := hsleft.symm.trans ((congrArg g hse).trans htleft)
    have him : τ.im = 0 := by rw [← heq, ofReal_im]
    simpa only [him, lt_self_iff_false] using hi
  have hraw0 : L.γ 1 - L.γ 0 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa only [hJ, sub_im, ofReal_im, zero_sub] using neg_ne_zero.mpr ha.ne'
  have hraw : ∀ᶠ τ in 𝓝 (1 : ℂ), L.γ τ - L.γ 0 ∈ slitPlane :=
    Filter.Tendsto.eventually (Filter.Tendsto.sub hc (tendsto_const_nhds (x := L.γ 0)))
      (isOpen_slitPlane.mem_nhds hraw0)
  have hW : ∀ᶠ τ in 𝓝 (1 : ℂ), τ ∈ L.W :=
    L.isOpen_W.mem_nhds (by simpa only [ofReal_one] using L.Icc_subset 1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  have hall : ∀ᶠ τ in 𝓝 (1 : ℂ), τ ∈ L.W ∧ L.γ τ - L.γ 0 ∈ slitPlane ∧
      (0 < τ.im → L.γ τ ∉ L.range ∧ L.γ τ - (J : ℂ) ∈ slitPlane) := by
    filter_upwards [hW, hraw, hoff, hslit] with τ hw hr ho hs
    exact ⟨hw, hr, fun hi => ⟨ho hi, hs hi⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r, hr, fun τ hτ => hball hτ, ?_⟩
  have hgr : Tendsto (fun x : ℝ => g (x : ℂ)) (𝓝 J) (𝓝 (1 : ℂ)) := by
    have hh := hgc.comp (f := Complex.ofReal) (x := J) Complex.continuous_ofReal.continuousAt
    simpa only [Function.comp_def, hgJ] using hh.tendsto
  have hrr : ∀ᶠ x : ℝ in 𝓝 J, L.γ (g (x : ℂ)) = (x : ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hright
  have hev : ∀ᶠ x : ℝ in 𝓝 J, g (x : ℂ) ∈ ball (1 : ℂ) r ∧ L.γ (g (x : ℂ)) = (x : ℂ) ∧
      (J < x → 0 < (g (x : ℂ)).im) := by
    filter_upwards [hgr.eventually (ball_mem_nhds (1 : ℂ) hr), hrr, hsign] with x hx he hs
    exact ⟨hx, he, hs.1⟩
  have hevr : ∀ᶠ x : ℝ in 𝓝[>] J, g (x : ℂ) ∈ ball (1 : ℂ) r ∧ L.γ (g (x : ℂ)) = (x : ℂ) ∧
      (J < x → 0 < (g (x : ℂ)).im) := nhdsWithin_le_nhds hev
  obtain ⟨x, hx, hxgt⟩ := (hevr.and self_mem_nhdsWithin).exists
  exact ⟨g (x : ℂ), hx.1, hx.2.2 hxgt, x, hxgt, hx.2.1⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.endpoint_chart
