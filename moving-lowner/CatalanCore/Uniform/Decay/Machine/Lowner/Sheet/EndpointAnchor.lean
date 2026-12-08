module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointRoot
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Selection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealSheet

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def rawBranch (ξ η : ℝ) (z : ℂ) : ℂ :=
  inverseSheet ξ η z (Complex.sqrt (z - ((ξ : ℂ) + (η : ℂ)*I)) *
    Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))

theorem rawBranch_real (ξ : ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    rawBranch ξ η (x : ℂ) = rawRealSheet ξ η x := by
  unfold rawBranch
  rw [real_raw_radical (by simpa using hη)]
  rfl

theorem rawBranch_differentiableAt (ξ η : ℝ) {z : ℂ}
    (ha : z - ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane)
    (hb : z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane) :
    DifferentiableAt ℂ (rawBranch ξ η) z := by
  have h1 := (Complex.differentiableAt_sqrt ha).comp z (differentiableAt_id.sub_const _)
  have h2 := (Complex.differentiableAt_sqrt hb).comp z (differentiableAt_id.sub_const _)
  exact ((differentiableAt_id.sub_const (ξ : ℂ)).add (h1.mul h2)).div_const (η : ℂ)

/-- The global plus trace agrees near a regular endpoint with the raw real branch. -/
theorem plusTrace_raw_near_endpoint (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (htan : (deriv L.γ 1).im < 0) :
    ∃ r > (0 : ℝ), ∀ t : OpenUnit, (t.val : ℂ) ∈ ball (1 : ℂ) r →
      plusTrace L ξ η J (fun t ht => hup t ⟨ht.1.le, ht.2⟩) t = rawBranch ξ η (L.γ (t.val : ℂ)) := by
  obtain ⟨r, hr, hq⟩ := q_raw_near_endpoint L hJ hup htan
  have hc : ContinuousAt L.γ (1 : ℂ) :=
    L.differentiableOn.differentiableAt (L.isOpen_W.mem_nhds (by simpa using L.Icc_subset 1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num))) |>.continuousAt
  have hsa : L.γ 1 - ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa only [hJ, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
      mul_one, mul_zero, zero_add, add_zero, zero_sub] using neg_ne_zero.mpr hη.ne'
  have hsb : L.γ 1 - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [hJ] using hη.ne'
  have hev : ∀ᶠ τ in 𝓝 (1 : ℂ), L.γ τ - ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane ∧
      L.γ τ - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    have h1 := (Filter.Tendsto.sub hc (tendsto_const_nhds (x := (ξ : ℂ) + (η : ℂ)*I))).eventually
      (isOpen_slitPlane.mem_nhds hsa)
    have h2 := (Filter.Tendsto.sub hc (tendsto_const_nhds (x := (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)))).eventually
      (isOpen_slitPlane.mem_nhds hsb)
    exact h1.and h2
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro t ht
  have htr : (t.val : ℂ) ∈ ball (1 : ℂ) r := ball_subset_ball (min_le_left _ _) ht
  have htd : (t.val : ℂ) ∈ ball (1 : ℂ) δ := ball_subset_ball (min_le_right _ _) ht
  let H : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (s : ℂ)).im := fun s hs => hup s ⟨hs.1.le, hs.2⟩
  let S := shoreAt L H t
  have hlim := S.plus_parameter_limit (ξ := ξ) (J := J) hη S.center
  have hγ := (L.hasStrictDerivAt (Ioo_subset_Icc_self t.property)).hasDerivAt.continuousAt
  have hcraw := (rawBranch_differentiableAt ξ η (hd htd).1 (hd htd).2).continuousAt.comp
    (f := L.γ) (x := (t.val : ℂ)) hγ
  have hsame : (fun τ : ℂ => rawBranch ξ η (L.γ τ)) =ᶠ[𝓝[upper] (t.val : ℂ)]
      (fun τ => sheet L ξ η J (L.γ τ)) := by
    have hb : ∀ᶠ τ in 𝓝[upper] (t.val : ℂ), τ ∈ ball (1 : ℂ) r :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds htr)
    filter_upwards [hb, self_mem_nhdsWithin] with τ hτ hi
    unfold rawBranch sheet radical
    rw [show q L J (L.γ τ) = Complex.sqrt (L.γ τ - ((ξ : ℂ) + (η : ℂ)*I)) by simpa only [ha] using hq τ ⟨hτ, hi⟩]
  have hrawlim := (hcraw.tendsto.mono_left nhdsWithin_le_nhds).congr' hsame
  haveI := upper_nhds_real_neBot t.val
  exact tendsto_nhds_unique hlim hrawlim

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.plusTrace_raw_near_endpoint
