module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.WindowSheet

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem upper_nhds_real_neBot (s : ℝ) : NeBot (𝓝[upper] (s : ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(s : ℂ) + ((ε/2 : ℝ) : ℂ)*I, ?_, ?_⟩
  · change 0 < ((s : ℂ) + ((ε/2 : ℝ) : ℂ)*I).im
    simpa using half_pos hε
  · rw [dist_comm, dist_eq_norm]
    have he : (s : ℂ) + ((ε/2 : ℝ) : ℂ)*I - (s : ℂ) = ((ε/2 : ℝ) : ℂ)*I := by ring
    rw [he, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith

namespace ShoreWindow
variable {L : AnalyticLeg} {t : ℝ} (S : ShoreWindow L t)

theorem plus_parameter_limit {ξ η J : ℝ} (hη : 0 < η) {s : ℝ} (hs : (s : ℂ) ∈ S.V) :
    Tendsto (fun τ : ℂ => sheet L ξ η J (L.γ τ)) (𝓝[upper] (s : ℂ))
      (𝓝 (branch ξ η J S.Ep (L.γ (s : ℂ)))) := by
  have hb := (S.branch_differentiableOn (ξ := ξ) (J := J) hη S.Ep_hol).differentiableAt
    (S.image_open.mem_nhds ⟨(s : ℂ), hs, rfl⟩)
  have hγ := L.differentiableOn.differentiableAt (L.isOpen_W.mem_nhds (S.subset hs))
  have hc := hb.continuousAt.comp (f := L.γ) (x := (s : ℂ)) hγ.continuousAt
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hV : ∀ᶠ τ in 𝓝[upper] (s : ℂ), τ ∈ S.V := nhdsWithin_le_nhds (S.isOpen.mem_nhds hs)
  filter_upwards [hV, self_mem_nhdsWithin] with τ hτ hi
  exact (S.plus_agrees ξ η J hτ hi).symm

theorem plus_compatible {s : ℝ} (R : ShoreWindow L s) {ξ η J : ℝ} (hη : 0 < η)
    {r : ℝ} (hrS : (r : ℂ) ∈ S.V) (hrR : (r : ℂ) ∈ R.V) :
    branch ξ η J S.Ep (L.γ (r : ℂ)) = branch ξ η J R.Ep (L.γ (r : ℂ)) := by
  haveI := upper_nhds_real_neBot r
  exact tendsto_nhds_unique (S.plus_parameter_limit hη hrS) (R.plus_parameter_limit hη hrR)

end ShoreWindow

abbrev OpenUnit := {t : ℝ // t ∈ Ioo (0 : ℝ) 1}

noncomputable def shoreAt (L : AnalyticLeg)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (t : OpenUnit) : ShoreWindow L t.val :=
  Classical.choice (exists_shoreWindow L t.property (hup t.val t.property))

noncomputable def plusTrace (L : AnalyticLeg) (ξ η J : ℝ)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (t : OpenUnit) : ℂ :=
  branch ξ η J (shoreAt L hup t).Ep (L.γ (t.val : ℂ))

/-- Plemelj traces patch continuously along the entire open arc. -/
theorem plusTrace_continuous (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0 < η)
    (hup : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) :
    Continuous (plusTrace L ξ η J hup) := by
  rw [continuous_iff_continuousAt]
  intro t
  let S := shoreAt L hup t
  have hc : ContinuousAt (fun r : OpenUnit => branch ξ η J S.Ep (L.γ (r.val : ℂ))) t := by
    have hb := (S.branch_differentiableOn (ξ := ξ) (J := J) hη S.Ep_hol).differentiableAt
      (S.image_open.mem_nhds ⟨(t.val : ℂ), S.center, rfl⟩)
    have hγreal := (L.hasStrictDerivAt (Ioo_subset_Icc_self t.property)).hasDerivAt.comp_ofReal.continuousAt
    have hγsub : ContinuousAt (fun r : OpenUnit => L.γ (r.val : ℂ)) t :=
      hγreal.comp (f := fun r : OpenUnit => r.val) (x := t) continuous_subtype_val.continuousAt
    exact hb.continuousAt.comp (f := fun r : OpenUnit => L.γ (r.val : ℂ)) (x := t) hγsub
  have hcast : Continuous (fun r : OpenUnit => (r.val : ℂ)) := Complex.continuous_ofReal.comp continuous_subtype_val
  have he : plusTrace L ξ η J hup =ᶠ[𝓝 t] (fun r : OpenUnit => branch ξ η J S.Ep (L.γ (r.val : ℂ))) := by
    filter_upwards [hcast.continuousAt.preimage_mem_nhds (S.isOpen.mem_nhds S.center)] with r hr
    exact ((S.plus_compatible (shoreAt L hup r) hη hr (shoreAt L hup r).center)).symm
  exact (continuousAt_congr he).mpr hc

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.plusTrace_continuous
