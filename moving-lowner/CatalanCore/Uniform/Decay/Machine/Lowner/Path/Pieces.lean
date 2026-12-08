module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Normalize
public import CatalanCore.Uniform.Decay.Machine.Gas.BallArc

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

def pathOn (γ : ℝ → ℂ) (J : Set ℝ) : ContourPath := ⟨γ, J, 0⟩

theorem tame_sigma {γ : ℝ → ℂ} (hc : Continuous γ) {J : Set ℝ}
    (hm : MeasurableSet J) (hs : IsSigmaCompact J) : (pathOn γ J).Tame := by
  refine ⟨hm, hc.measurable.aemeasurable, ?_⟩
  have hsite : Continuous (pathOn γ J).site := hc.prodMk continuous_const
  obtain ⟨K, hK, hcov⟩ := hs.image hsite
  change MeasurableSet ((pathOn γ J).site '' J)
  rw [← hcov]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

theorem sigma_Ioi (a : ℝ) : IsSigmaCompact (Ioi a) := by
  rw [isSigmaCompact_iff_sigmaCompactSpace]
  haveI := (isOpen_Ioi (a := a)).locallyCompactSpace
  infer_instance

theorem pathOn_congr_open {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {J : Set ℝ} (hJ : IsOpen J) (hσ : IsSigmaCompact J) (he : EqOn f g J) :
    (pathOn f J).measure = (pathOn g J).measure := by
  have hder : ∀ t ∈ J, deriv f t = deriv g t := by
    intro t ht
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => he hs
  have hw : (fun t => ENNReal.ofReal ‖deriv f t‖) =ᵐ[volume.restrict J]
      (fun t => ENNReal.ofReal ‖deriv g t‖) := by
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    rw [hder t ht]
  have hm : (volume.restrict J).withDensity (fun t => ENNReal.ofReal ‖deriv f t‖) =
      (volume.restrict J).withDensity (fun t => ENNReal.ofReal ‖deriv g t‖) := withDensity_congr_ae hw
  simp only [ContourPath.measure, if_pos (tame_sigma hf hJ.measurableSet hσ),
    if_pos (tame_sigma hg hJ.measurableSet hσ)]
  change Measure.map (pathOn f J).site ((volume.restrict J).withDensity fun t => ENNReal.ofReal ‖deriv f t‖) = _
  rw [hm]
  apply Measure.map_congr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
  change (f t, 0, 0) = (g t, 0, 0)
  rw [he ht]

/-- Split a half-line path at a positive time; the initial endpoint has zero
arclength mass, and both pieces retain their genuine arclength measures. -/
theorem pathOn_split {γ : ℝ → ℂ} (hc : Continuous γ) {T : ℝ} (hT : 0 ≤ T) :
    (pathOn γ (Ioi 0)).measure =
      (pathOn γ (Icc 0 T)).measure + (pathOn γ (Ioi T)).measure := by
  have ht0 := tame_sigma hc measurableSet_Ioi (sigma_Ioi 0)
  have htc : (pathOn γ (Icc 0 T)).Tame := tame_sigma hc measurableSet_Icc isCompact_Icc.isSigmaCompact
  have htt := tame_sigma hc measurableSet_Ioi (sigma_Ioi T)
  have hunion : Icc (0 : ℝ) T ∪ Ioi T = Ici 0 := by ext t; simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]; constructor <;> intro h; rcases h with h | h <;> linarith; by_cases ht : t ≤ T; exact Or.inl ⟨h,ht⟩; exact Or.inr (lt_of_not_ge ht)
  have hd : Disjoint (Icc (0 : ℝ) T) (Ioi T) := by
    apply Set.disjoint_left.mpr
    intro t ht hti
    exact not_le_of_gt hti ht.2
  have hm : (volume : Measure ℝ).restrict (Ioi 0) = volume.restrict (Icc 0 T) + volume.restrict (Ioi T) := by
    rw [restrict_Ioi_eq_restrict_Ici, ← hunion, Measure.restrict_union hd measurableSet_Ioi]
  simp only [ContourPath.measure, if_pos ht0, if_pos htc, if_pos htt]
  change Measure.map (pathOn γ (Ioi 0)).site ((volume.restrict (Ioi 0)).withDensity _) = _
  have hsite : Measurable (pathOn γ (Ioi 0)).site := hc.measurable.prodMk measurable_const
  rw [hm, withDensity_add_measure, Measure.map_add _ _ hsite]
  rfl

/-- A bounded parameter interval of a Lipschitz path has finite arclength. -/
theorem bounded_length {L : ℝ≥0} {γ : ℝ → ℂ} (hγ : LipschitzWith L γ) (T : ℝ) :
    (∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal ‖deriv γ t‖) ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := ∫⁻ t in Icc (0 : ℝ) T, ENNReal.ofReal (L : ℝ))
  · simp only [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_Icc_lt_top.ne)
  · apply lintegral_mono
    intro t
    exact ENNReal.ofReal_le_ofReal (norm_deriv_le_of_lipschitz hγ)

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
