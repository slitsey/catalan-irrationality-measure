module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealSheet

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- The principal root includes its boundary value from above on the negative axis. -/
theorem sqrt_continuousOn_closedUpper : ContinuousOn Complex.sqrt {z : ℂ | 0 ≤ z.im} := by
  let f : ℂ → ℂ := fun z => (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ) +
    (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * I
  have hf : Continuous f := by dsimp [f]; fun_prop
  apply hf.continuousOn.congr
  intro z hz
  change 0 ≤ z.im at hz
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [if_pos hz, one_mul]
  rfl

theorem q_continuousWithinAt_real (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x ≠ J) : ContinuousWithinAt (q L J) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
  have hr : ContinuousWithinAt (fun z : ℂ => Complex.sqrt (z - (J : ℂ)))
      {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
    have hi : ContinuousWithinAt (fun z : ℂ => z - (J : ℂ)) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by fun_prop
    apply (sqrt_continuousOn_closedUpper ((x : ℂ) - (J : ℂ)) (by simp)).comp (f := fun z : ℂ => z - (J : ℂ)) (x := (x : ℂ)) hi
    intro z hz
    simpa using hz
  have he := (((arcLog_differentiableAt L (real_not_mem_arc L hJ hup hx)).continuousAt.neg).div_const (2 : ℂ)).cexp
  exact hr.mul he.continuousWithinAt

theorem sheet_continuousWithinAt_real (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (hJ : L.γ 1 = (J : ℂ)) (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x ≠ J) : ContinuousWithinAt (sheet L ξ η J) upper (x : ℂ) := by
  have hlow : (x : ℂ) - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa using hη.ne'
  have hi : ContinuousAt (fun z : ℂ => z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)) (x : ℂ) := by fun_prop
  have hr := (Complex.differentiableAt_sqrt hlow).continuousAt.comp
    (f := fun z : ℂ => z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)) (x := (x : ℂ)) hi
  have hq := q_continuousWithinAt_real L hJ hup hx
  have hc : ContinuousWithinAt (sheet L ξ η J) {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
    change ContinuousWithinAt (fun z : ℂ => (z - (ξ : ℂ) + q L J z * Complex.sqrt (z - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I))) / (η : ℂ)) _ _
    exact ((continuousWithinAt_id.sub_const (ξ : ℂ)).add (hq.mul hr.continuousWithinAt)).div_const (η : ℂ)
  exact hc.mono (by
    intro z hz
    change 0 < z.im at hz
    change 0 ≤ z.im
    exact hz.le)

/-- The boundary limit of the selected base sheet approaches the cover from above. -/
theorem sheet_tendsto_real (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x ≠ J) :
    Tendsto (sheet L ξ η J) (𝓝[upper] (x : ℂ)) (𝓝[upper] (sheet L ξ η J (x : ℂ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨sheet_continuousWithinAt_real L hη hJ hup hx, ?_⟩
  have hxoff := real_not_mem_arc L hJ hup hx
  have heoff : ∀ᶠ z in 𝓝[upper] (x : ℂ), z ∉ L.range :=
    nhdsWithin_le_nhds (L.isCompact_range.isClosed.isOpen_compl.mem_nhds hxoff)
  filter_upwards [heoff, self_mem_nhdsWithin] with z hz hzi
  exact sheet_upper L hη ha hJ hz hzi

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_tendsto_real
