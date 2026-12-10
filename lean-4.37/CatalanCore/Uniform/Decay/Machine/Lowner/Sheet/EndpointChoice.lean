module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointAnchor

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- The negative marked real end supplies the interior anchor required to
select the physical shore on the whole arc. -/
theorem negative_anchor_of_endpoint (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (htan : (deriv L.γ 1).im < 0) {W : ℂ → ℂ} {k : ℂ}
    (hW : Tendsto W (𝓝[upper] (rawRealSheet ξ η J)) (𝓝 k)) (hk : k.im < 0) :
    ∃ t : OpenUnit, (W (plusTrace L ξ η J (fun t ht => hup t ⟨ht.1.le, ht.2⟩) t)).im < 0 := by
  let H : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im := fun t ht => hup t ⟨ht.1.le, ht.2⟩
  obtain ⟨r, hr, htrace⟩ := plusTrace_raw_near_endpoint L hη ha hJ hup htan
  have hsa : (J : ℂ) - ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa using neg_ne_zero.mpr hη.ne'
  have hsb : (J : ℂ) - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa using hη.ne'
  have hraw : ContinuousAt (rawBranch ξ η) (L.γ 1) := by
    rw [hJ]
    exact (rawBranch_differentiableAt ξ η hsa hsb).continuousAt
  have hγ : ContinuousAt (fun s : ℝ => L.γ (s : ℂ)) (1 : ℝ) :=
    (L.hasStrictDerivAt (show (1 : ℝ) ∈ Icc 0 1 by norm_num)).hasDerivAt.comp_ofReal.continuousAt
  have hc := hraw.comp (f := fun s : ℝ => L.γ (s : ℂ)) (x := (1 : ℝ)) hγ
  have hl : Tendsto (fun s : ℝ => rawBranch ξ η (L.γ (s : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 (rawRealSheet ξ η J)) := by
    have hh : Tendsto (fun s : ℝ => rawBranch ξ η (L.γ (s : ℂ))) (𝓝 (1 : ℝ)) (𝓝 (rawRealSheet ξ η J)) := by
      simpa only [Function.comp_def, ofReal_one, hJ, rawBranch_real ξ hη J] using hc.tendsto
    exact hh.mono_left nhdsWithin_le_nhds
  have hcast : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [ofReal_one] using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto
  have hb : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), (s : ℂ) ∈ ball (1 : ℂ) r := hcast.eventually (ball_mem_nhds (1 : ℂ) hr)
  have hupper : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), rawBranch ξ η (L.γ (s : ℂ)) ∈ upper := by
    filter_upwards [nhdsWithin_le_nhds hb,
      nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin] with s hs hs0 hs1
    have hh := plusTrace_upper L hη ha hJ H (⟨s, hs0, hs1⟩ : OpenUnit)
    rw [htrace ⟨s, hs0, hs1⟩ hs] at hh
    exact hh
  have hlu : Tendsto (fun s : ℝ => rawBranch ξ η (L.γ (s : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝[upper] (rawRealSheet ξ η J)) := tendsto_nhdsWithin_iff.mpr ⟨hl, hupper⟩
  have hwi : Tendsto (fun s : ℝ => (W (rawBranch ξ η (L.γ (s : ℂ)))).im)
      (𝓝[<] (1 : ℝ)) (𝓝 k.im) := Complex.continuous_im.continuousAt.tendsto.comp (hW.comp hlu)
  have hn : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), (W (rawBranch ξ η (L.γ (s : ℂ)))).im < 0 :=
    hwi.eventually (gt_mem_nhds hk)
  have hall : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), ∃ hs : s ∈ Ioo (0 : ℝ) 1,
      (W (plusTrace L ξ η J H ⟨s, hs⟩)).im < 0 := by
    filter_upwards [nhdsWithin_le_nhds hb,
      nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin, hn] with s hs hs0 hs1 hneg
    refine ⟨⟨hs0, hs1⟩, ?_⟩
    rw [htrace ⟨s, hs0, hs1⟩ hs]
    exact hneg
  obtain ⟨s, hs, hneg⟩ := hall.exists
  exact ⟨⟨s, hs⟩, hneg⟩

/-- The regular-end marking selects the deck of the positive-level lift globally. -/
theorem select_deck_of_endpoint (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (htan : (deriv L.γ 1).im < 0) {W : ℂ → ℂ} {k : ℂ}
    (hWc : ContinuousOn W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hW : Tendsto W (𝓝[upper] (rawRealSheet ξ η J)) (𝓝 k)) (hk : k.im < 0)
    (v : OpenUnit → ℂ) (hv : ∀ t, 0 < (v t).im)
    (hp : ∀ t, projection ξ η (v t) = L.γ (t.val : ℂ)) (hl : ∀ t, 0 < (W (v t)).im) :
    ∀ t : OpenUnit, plusTrace L ξ η J (fun t ht => hup t ⟨ht.1.le, ht.2⟩) t = deck (v t) :=
  select_deck_of_negative_anchor L hη ha hJ (fun t ht => hup t ⟨ht.1.le, ht.2⟩)
    hWc hodd v hv hp hl (negative_anchor_of_endpoint L hη ha hJ hup htan hW hk)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.select_deck_of_endpoint
