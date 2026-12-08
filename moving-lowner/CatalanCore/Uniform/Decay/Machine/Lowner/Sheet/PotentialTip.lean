module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialInterior

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

/-- The square identity removes the tip singularity independently of the arc logarithm. -/
theorem q_tendsto_tip (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ)) :
    Tendsto (q L J) (𝓝[L.rangeᶜ] (L.γ 0)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh : Tendsto (fun z : ℂ => Real.sqrt ‖z - L.γ 0‖) (𝓝[L.rangeᶜ] (L.γ 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => Real.sqrt ‖z - L.γ 0‖) (L.γ 0) := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change Real.sqrt ‖z - L.γ 0‖ = ‖q L J z‖
  rw [← q_square L hJ hz, norm_pow, Real.sqrt_sq (norm_nonneg _)]

theorem sheet_tendsto_tip (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ)) :
    Tendsto (sheet L ξ η J) (𝓝[L.rangeᶜ] (L.γ 0)) (𝓝 I) := by
  have hs : L.γ 0 - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    have hi : 0 < (L.γ 0 - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)).im := by rw [ha]; simpa using add_pos hη hη
    exact ne_of_gt hi
  have hc := (Complex.differentiableAt_sqrt hs).continuousAt.comp
    (f := fun z : ℂ => z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)) (x := L.γ 0)
    (continuousAt_id.sub continuousAt_const)
  have hr := (q_tendsto_tip L hJ).mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hid : Tendsto (fun z : ℂ => z - (ξ : ℂ)) (𝓝[L.rangeᶜ] (L.γ 0)) (𝓝 (L.γ 0 - (ξ : ℂ))) :=
    (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hh := (hid.add hr).div_const (η : ℂ)
  have he : (L.γ 0 - (ξ : ℂ) + 0 * Complex.sqrt (L.γ 0 - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I))) / (η : ℂ) = I := by
    rw [ha]
    field_simp [show (η : ℂ) ≠ 0 by exact_mod_cast hη.ne']
    ring
  change Tendsto (fun z => (z - (ξ : ℂ) + q L J z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I))) / (η : ℂ)) _ _
  simpa only [Function.comp_def, he] using hh

/-- The real primitive has value zero at the tip and extends continuously there. -/
theorem upperPotential_continuousAt_tip (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hW : ContinuousAt W I) (hWI : W I = 0) :
    ContinuousAt (upperPotential L ξ η J W) (L.γ 0) := by
  classical
  have hh := hW.tendsto.comp (sheet_tendsto_tip L hη ha hJ)
  have hr : Tendsto (fun z => (physicalPrimitive L ξ η J W z).re)
      (𝓝[L.rangeᶜ] (L.γ 0)) (𝓝 (0 : ℝ)) := by
    have he := Complex.continuous_re.continuousAt.tendsto.comp (hh.const_mul (-2 : ℂ))
    simpa only [hWI, mul_zero, zero_re, physicalPrimitive, Function.comp_def] using he
  have hl : Tendsto (upperPotential L ξ η J W) (𝓝 (L.γ 0)) (𝓝 (0 : ℝ)) := by
    exact (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℝ)) _ _).if
      (p := fun z => z ∈ L.range) (by
        change Tendsto (fun z => (physicalPrimitive L ξ η J W z).re) (𝓝 (L.γ 0) ⊓ 𝓟 {z | z ∉ L.range}) (𝓝 (0 : ℝ)) at hr
        exact hr)
  have hv : upperPotential L ξ η J W (L.γ 0) = 0 := by
    unfold upperPotential
    exact if_pos ⟨0, by norm_num, by simp⟩
  simpa only [ContinuousAt, hv] using hl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperPotential_continuousAt_tip
