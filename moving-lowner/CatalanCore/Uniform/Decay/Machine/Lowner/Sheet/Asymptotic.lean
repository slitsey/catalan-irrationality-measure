module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RootInfinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Geometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

/-- The arc formula selects the square root normalized at the positive infinity lift. -/
theorem q_ratio_tendsto (L : AnalyticLeg) (J : ℝ) {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l, 0 < (z i).im) :
    Tendsto (fun i => q L J (z i) / Complex.sqrt (z i)) l (𝓝 1) := by
  have hs := sqrt_ratio_tendsto (c := (J : ℂ)) (by simp) hup (tendsto_norm_cocompact_atTop.comp hz)
  have he := (((arcLog_tendsto_zero L).comp hz).neg.div_const (2 : ℂ)).cexp
  have hl := hs.mul he
  simp only [neg_zero, zero_div, Complex.exp_zero, mul_one] at hl
  apply hl.congr'
  exact Eventually.of_forall fun i => by dsimp [q, cutRoot]; ring

theorem radical_ratio_tendsto (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0 < η)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l, 0 < (z i).im) :
    Tendsto (fun i => radical L ξ η J (z i) / z i) l (𝓝 1) := by
  have hc : ((starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)).im ≤ 0 := by simpa using neg_nonpos.mpr hη.le
  have hs := sqrt_ratio_tendsto hc hup (tendsto_norm_cocompact_atTop.comp hz)
  have hl := (q_ratio_tendsto L J hz hup).mul hs
  simp only [mul_one] at hl
  apply hl.congr'
  exact Eventually.of_forall fun i => by
    change (q L J (z i) / Complex.sqrt (z i)) *
        (Complex.sqrt (z i - (starRingEnd ℂ) ((ξ : ℂ) + (η : ℂ)*I)) / Complex.sqrt (z i)) = radical L ξ η J (z i) / z i
    rw [div_mul_div_comm, ← pow_two, sqrt_square]
    rfl

theorem sheet_ratio_tendsto (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0 < η)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l, 0 < (z i).im) :
    Tendsto (fun i => sheet L ξ η J (z i) / z i) l (𝓝 (2 / (η : ℂ))) := by
  have hn := tendsto_norm_cocompact_atTop.comp hz
  have hx : Tendsto (fun i => (ξ : ℂ) / z i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, Function.comp_def] using tendsto_const_nhds.div_atTop hn
  have hOne : Tendsto (fun _ : ι => (1 : ℂ)) l (𝓝 1) := tendsto_const_nhds
  have hl := ((hOne.sub hx).add (radical_ratio_tendsto L ξ J hη hz hup)).div_const (η : ℂ)
  simp only [sub_zero, one_add_one_eq_two] at hl
  apply hl.congr'
  filter_upwards [hup] with i hi
  have hzi : z i ≠ 0 := by intro he; simpa [he] using hi
  change ((1 - (ξ : ℂ) / z i) + radical L ξ η J (z i) / z i) / (η : ℂ) = sheet L ξ η J (z i) / z i
  unfold sheet inverseSheet
  field_simp
  <;> ring

theorem sheet_norm_tendsto (L : AnalyticLeg) (ξ J : ℝ) {η : ℝ} (hη : 0 < η)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (cocompact ℂ)) (hup : ∀ᶠ i in l, 0 < (z i).im) :
    Tendsto (fun i => ‖sheet L ξ η J (z i)‖) l atTop := by
  let c : ℝ := ‖(2 : ℂ) / (η : ℂ)‖ / 2
  have hc : 0 < c := by
    apply half_pos
    apply norm_pos_iff.mpr
    exact div_ne_zero (by norm_num) (by exact_mod_cast hη.ne')
  have hcn : c < ‖(2 : ℂ) / (η : ℂ)‖ := by dsimp [c] at hc ⊢; linarith
  have hh := (sheet_ratio_tendsto L ξ J hη hz hup).norm.eventually (lt_mem_nhds hcn)
  have hn := (tendsto_norm_cocompact_atTop.comp hz).const_mul_atTop hc
  apply tendsto_atTop_mono' l _ hn
  filter_upwards [hh] with i hi
  rw [norm_div] at hi
  by_cases hzi : z i = 0
  · simp [hzi]
  · have hi0 : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
    have he := (lt_div_iff₀ hi0).mp hi
    exact he.le

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.q_ratio_tendsto
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_ratio_tendsto
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_norm_tendsto
