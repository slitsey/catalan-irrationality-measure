module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcLog
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric

/-- A positive transverse derivative fixes both signs at a real crossing. -/
theorem real_sign_near_zero {f : ℝ → ℝ} {a c : ℝ}
    (hf : HasDerivAt f c a) (hc : 0 < c) (ha : f a = 0) :
    ∀ᶠ x in 𝓝 a, (a < x → 0 < f x) ∧ (x < a → f x < 0) := by
  have hs := hf.tendsto_slope.eventually (lt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff] at hs
  filter_upwards [hs] with x hx
  constructor
  · intro hax
    have hh := hx hax.ne'
    rw [slope_def_field, ha, sub_zero] at hh
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hax)).mp hh
  · intro hxa
    have hh := hx hxa.ne
    rw [slope_def_field, ha, sub_zero] at hh
    rcases div_pos_iff.mp hh with h | h
    · exact (not_lt_of_gt (sub_neg.mpr hxa) h.2).elim
    · exact h.1

/-- The compact-leg separation estimate also holds at either endpoint. -/
theorem closed_leg_separation (L : AnalyticLeg) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ε ≤ |s-t| → ρ ≤ ‖L.γ (s : ℂ) - L.γ (t : ℂ)‖ := by
  let K : Set ℝ := Icc (0 : ℝ) 1 ∩ {s | ε ≤ |s-t|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hc : ContinuousOn (fun s : ℝ => ‖L.γ (s : ℂ) - L.γ (t : ℂ)‖) (Icc (0 : ℝ) 1) :=
    ((L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun s hs => L.Icc_subset s hs)).sub continuousOn_const).norm
  by_cases hn : K.Nonempty
  · obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hn (hc.mono inter_subset_left)
    refine ⟨‖L.γ (s : ℂ) - L.γ (t : ℂ)‖, ?_, fun r hr he => hmin ⟨hr, he⟩⟩
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have hh := L.injOn hs.1 ht he
    have hsep : ε ≤ |s-t| := hs.2
    simp only [hh, sub_self, abs_zero] at hsep
    linarith
  · exact ⟨1, one_pos, fun s hs he => (hn ⟨s, hs, he⟩).elim⟩

/-- A local inverse of the endpoint is positively oriented on the real axis
when the arc arrives with negative imaginary tangent. -/
theorem endpoint_inverse_germ (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (htan : (deriv L.γ 1).im < 0) :
    ∃ g : ℂ → ℂ, ContinuousAt g (J : ℂ) ∧ g (J : ℂ) = 1 ∧
      (∀ᶠ τ in 𝓝 (1 : ℂ), g (L.γ τ) = τ) ∧
      (∀ᶠ z in 𝓝 (J : ℂ), L.γ (g z) = z) ∧
      (∀ᶠ x : ℝ in 𝓝 J, (J < x → 0 < (g (x : ℂ)).im) ∧ (x < J → (g (x : ℂ)).im < 0)) := by
  have hs : HasStrictDerivAt L.γ (deriv L.γ 1) 1 := by
    simpa only [ofReal_one] using L.hasStrictDerivAt (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hn : deriv L.γ 1 ≠ 0 := by intro he; simpa [he] using htan
  let g := hs.localInverse L.γ (deriv L.γ 1) 1 hn
  have hi := hs.to_localInverse hn
  have hleft : ∀ᶠ τ in 𝓝 (1 : ℂ), g (L.γ τ) = τ := hs.eventually_left_inverse hn
  have hright : ∀ᶠ z in 𝓝 (J : ℂ), L.γ (g z) = z := by simpa only [g, hJ] using hs.eventually_right_inverse hn
  have hgJ : g (J : ℂ) = 1 := by simpa only [hJ] using Filter.EventuallyEq.eq_of_nhds hleft
  have hgi : HasDerivAt g (deriv L.γ 1)⁻¹ (J : ℂ) := by simpa only [g, hJ] using hi.hasDerivAt
  have hgr := hgi.comp_ofReal
  have him : HasDerivAt (fun x : ℝ => (g (x : ℂ)).im) ((deriv L.γ 1)⁻¹).im J := by
    simpa only [Function.comp_def, imCLM_apply] using imCLM.hasFDerivAt.comp_hasDerivAt J hgr
  have hip : 0 < ((deriv L.γ 1)⁻¹).im := by
    rw [inv_im]
    exact div_pos (neg_pos.mpr htan) (normSq_pos.mpr hn)
  refine ⟨g, hgi.continuousAt, hgJ, hleft, hright, ?_⟩
  exact real_sign_near_zero him hip (by rw [hgJ, one_im])

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.endpoint_inverse_germ
