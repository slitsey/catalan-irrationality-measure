module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelCompact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem modelFrame_base_upper (p : Beta.Tuple) (upper : Bool) (w d q s : ℂ) :
    modelFrame p 1 1 upper w d q s = modelFrame p 1 1 true w d q s := by
  cases upper <;> simp [modelFrame]

theorem modelGauge_continuity (sign : ℂ) (upper : Bool) {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, ‖modelGauge sign κ' upper - modelGauge sign κ upper‖ ≤ ε ∧
      ‖modelGauge sign⁻¹ κ'⁻¹ upper - modelGauge sign⁻¹ κ⁻¹ upper‖ ≤ ε := by
  have hG := (modelGauge_analyticAt sign upper hκ).continuousAt
  have hI : ContinuousAt (fun a : ℂ => modelGauge sign⁻¹ a⁻¹ upper) κ := by
    exact ((modelGauge_analyticAt sign⁻¹ upper (inv_ne_zero hκ)).comp (analyticAt_id.inv hκ)).continuousAt
  have h1 : Tendsto (fun a => ‖modelGauge sign a upper - modelGauge sign κ upper‖) (𝓝 κ) (𝓝 0) := by
    simpa using (hG.tendsto.sub_const (modelGauge sign κ upper)).norm
  have h2 : Tendsto (fun a : ℂ => ‖modelGauge sign⁻¹ a⁻¹ upper - modelGauge sign⁻¹ κ⁻¹ upper‖) (𝓝 κ) (𝓝 0) := by
    simpa using (hI.tendsto.sub_const (modelGauge sign⁻¹ κ⁻¹ upper)).norm
  filter_upwards [h1.eventually (gt_mem_nhds hε), h2.eventually (gt_mem_nhds hε)] with a ha hb
  exact ⟨ha.le, hb.le⟩

/-- Compact model continuity is reduced to the two finite diagonal phase gauges. -/
theorem CurveData.model_parameter_continuity {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) {sign : ℂ} (hsign : ‖sign‖ = 1)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ X.U) (hKm : ∀ z ∈ K, z ≠ -1)
    {κ : ℂ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ' in 𝓝 κ, ∀ z ∈ K, z.im ≠ 0 →
      ‖physicalModel p sign κ' X.H z - physicalModel p sign κ X.H z‖ ≤ ε ∧
      ‖(physicalModel p sign κ' X.H z)⁻¹ - (physicalModel p sign κ X.H z)⁻¹‖ ≤ ε := by
  obtain ⟨B, hB, hb⟩ := X.compact_model_bound p K hK hKU hKm
  let η := ε / (B + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hBη : B * η ≤ ε := by
    calc
      _ ≤ (B + 1) * η := by nlinarith
      _ = ε := by dsimp [η]; field_simp
  have hg : ∀ᶠ κ' in 𝓝 κ, ∀ upper : Bool,
      ‖modelGauge sign κ' upper - modelGauge sign κ upper‖ ≤ η ∧
        ‖modelGauge sign⁻¹ κ'⁻¹ upper - modelGauge sign⁻¹ κ⁻¹ upper‖ ≤ η := by
    rw [Filter.eventually_all]
    intro upper
    exact modelGauge_continuity sign upper hκ hη
  have hsn : sign ≠ 0 := by intro he; simp [he] at hsign
  filter_upwards [hg, continuousAt_id.eventually_ne hκ] with κ' hgage hk'
  change κ' ≠ 0 at hk'
  intro z hz him
  have hw := phaseRoot_ne_zero (X.coefficient_ne z (hKU hz)) him
  have hz0 : z ≠ 0 := by intro he; have hh := X.negative_re z (hKU hz); simpa [he] using hh
  have hz1 : z ≠ 1 := by intro he; have hh := X.negative_re z (hKU hz); norm_num [he] at hh
  have hd := (rowCoefficient_germ p (X.analytic z (hKU hz)).2.1
    (rootCoefficient_analyticAt_left (X.negative_re z (hKU hz))) hz0 hz1
    (X.coefficient_ne z (hKU hz)) (rootCoefficient_ne_of_ne_one hz1)).2
  let M := modelFrame p 1 1 true (phaseRoot X.H z) (rowCoefficient p X.H rootCoefficient z) (Beta.z₂ z) (Beta.sq z)
  have hMb : ‖M‖ ≤ B ∧ ‖M⁻¹‖ ≤ B := by
    simpa only [physicalModel, modelFrame_base_upper] using hb 1 1 (by norm_num) (by norm_num) z hz him
  let upper := decide (0 ≤ z.im)
  have hF : physicalModel p sign κ' X.H z - physicalModel p sign κ X.H z =
      M * (modelGauge sign κ' upper - modelGauge sign κ upper) := by
    dsimp only [physicalModel, M, upper]
    rw [modelFrame_factor p sign κ' _ hw, modelFrame_factor p sign κ _ hw, mul_sub]
  have hI : (physicalModel p sign κ' X.H z)⁻¹ - (physicalModel p sign κ X.H z)⁻¹ =
      (modelGauge sign⁻¹ κ'⁻¹ upper - modelGauge sign⁻¹ κ⁻¹ upper) * M⁻¹ := by
    dsimp only [physicalModel, M, upper]
    rw [modelFrame_inverse_factor p hsn hk' hw hd (Beta.z₂_ne_zero z) (Beta.sq_ne_zero_offReal him),
      modelFrame_inverse_factor p hsn hκ hw hd (Beta.z₂_ne_zero z) (Beta.sq_ne_zero_offReal him),
      modelFrame_base_inverse p hw hd (Beta.z₂_ne_zero z) (Beta.sq_ne_zero_offReal him), sub_mul]
  constructor
  · rw [hF]
    exact (norm_mul_le _ _).trans ((mul_le_mul hMb.1 (hgage upper).1 (norm_nonneg _) hB.le).trans hBη)
  · rw [hI]
    have hh := mul_le_mul (hgage upper).2 hMb.2 (norm_nonneg _) hη.le
    exact (norm_mul_le _ _).trans (hh.trans (by simpa only [mul_comm] using hBη))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
