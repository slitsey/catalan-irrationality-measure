module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootContinuation
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootInfinity
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Infinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology

noncomputable def inverseRoot (w : ℂ) : ℂ := Complex.sqrt (1 - w ^ 2)

theorem inverseRoot_zero : inverseRoot 0 = 1 := by norm_num [inverseRoot]

theorem inverseRoot_squared (w : ℂ) : inverseRoot w ^ 2 = 1 - w ^ 2 := by
  exact LownerSheet.sqrt_square _

theorem inverseRoot_analytic_zero : AnalyticAt ℂ inverseRoot 0 := by
  have hf : AnalyticAt ℂ (fun w : ℂ => 1 - w ^ 2) 0 := analyticAt_const.sub (analyticAt_id.pow 2)
  exact Beta.analyticAt_sqrt_comp hf (Or.inl (by norm_num))

theorem sq_inversion_eventually : ∀ᶠ z : ℂ in cobounded ℂ,
    Beta.sq z = z * inverseRoot z⁻¹ := by
  have hroot : Tendsto (fun z : ℂ => inverseRoot z⁻¹) (cobounded ℂ) (𝓝 1) := by
    have ht := inverseRoot_analytic_zero.continuousAt.tendsto.comp tendsto_inv₀_cobounded
    rw [inverseRoot_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun _ => rfl)
  have hsum : Tendsto (fun z : ℂ => Beta.sq z / z + inverseRoot z⁻¹) (cobounded ℂ) (𝓝 2) := by
    simpa only [show (1 : ℂ) + 1 = 2 by norm_num] using Beta.tendsto_sq_ratio.add hroot
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, Beta.sq z / z + inverseRoot z⁻¹ ≠ 0 :=
    hsum.eventually (eventually_ne_nhds (by norm_num : (2 : ℂ) ≠ 0))
  filter_upwards [hne, tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with z hz hzN
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzN
  have hs : (Beta.sq z / z) ^ 2 = 1 - z⁻¹ ^ 2 := by
    rw [div_pow, Beta.sq_squared]
    field_simp
    <;> ring
  have hr := inverseRoot_squared z⁻¹
  have hp : (Beta.sq z / z - inverseRoot z⁻¹) * (Beta.sq z / z + inverseRoot z⁻¹) = 0 := by
    linear_combination hs - hr
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hz)
  have hh := (div_eq_iff hz0).mp he
  exact hh.trans (mul_comm _ _)

theorem exists_inverseRoot_disc : ∃ r > (0 : ℝ),
    (∀ w ∈ ball (0 : ℂ) r, AnalyticAt ℂ inverseRoot w ∧ inverseRoot w ≠ 0 ∧ 1 + inverseRoot w ≠ 0) ∧
    ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → Beta.sq w⁻¹ = w⁻¹ * inverseRoot w := by
  have hn0 : inverseRoot 0 ≠ 0 := by rw [inverseRoot_zero]; norm_num
  have hn1 : 1 + inverseRoot 0 ≠ 0 := by rw [inverseRoot_zero]; norm_num
  have hevent : ∀ᶠ w : ℂ in 𝓝 0, AnalyticAt ℂ inverseRoot w ∧ inverseRoot w ≠ 0 ∧ 1 + inverseRoot w ≠ 0 :=
    inverseRoot_analytic_zero.eventually_analyticAt.and
      ((inverseRoot_analytic_zero.continuousAt.eventually_ne hn0).and
        ((continuousAt_const.add inverseRoot_analytic_zero.continuousAt).eventually_ne hn1))
  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  obtain ⟨r2, hr2, hInv⟩ := LimitProof.exists_infty_radius sq_inversion_eventually
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_, ?_⟩
  · intro w hw
    exact hball (ball_subset_ball (min_le_left _ _) hw)
  · intro w hw hw0
    have hh := hInv w (ball_subset_ball (min_le_right _ _) hw) hw0
    change Beta.sq w⁻¹ = w⁻¹ * inverseRoot (w⁻¹)⁻¹ at hh
    simpa only [inv_inv] using hh

theorem inverse_z₂ {w : ℂ} (hw : w ≠ 0)
    (hs : Beta.sq w⁻¹ = w⁻¹ * inverseRoot w) :
    Beta.z₂ w⁻¹ = w⁻¹ * (1 + inverseRoot w) := by
  rw [Beta.z₂, hs]
  ring

theorem inverse_z₁ {w : ℂ} (hw : w ≠ 0)
    (hs : Beta.sq w⁻¹ = w⁻¹ * inverseRoot w) :
    Beta.z₁ w⁻¹ = w * (1 + inverseRoot w)⁻¹ := by
  have hh : Beta.z₁ w⁻¹ = (Beta.z₂ w⁻¹)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (show Beta.z₂ w⁻¹ * Beta.z₁ w⁻¹ = 1 by
      rw [mul_comm, Beta.z₁_mul_z₂])).symm
  rw [hh, inverse_z₂ hw hs, mul_inv_rev, inv_inv]
  ring

#print axioms exists_inverseRoot_disc
#print axioms inverse_z₁

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
