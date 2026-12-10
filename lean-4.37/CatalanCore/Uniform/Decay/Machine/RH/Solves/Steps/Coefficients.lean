module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Exterior
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.ExteriorUniform
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Infinity
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

theorem exterior_filter_neBot : NeBot (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) := by
  apply Filter.hasBasis_cobounded_norm.inf_principal_neBot_iff.mpr
  intro R _
  refine ⟨(max R 1 : ℝ) * Complex.I, ?_, ?_⟩
  · simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (le_max_right R 1))] using le_max_left R 1
  · simpa using (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right R 1)))

theorem exterior_column_eq {p : Beta.Tuple} {t k : ℂ}
    {v : ℂ → Fin 4 → ℂ} {a : Fin 4 → ℂ} (hv : Beta.IsRow p t k a v)
    {z : ℂ} (hz : z.im ≠ 0) :
    extendFrom {w : ℂ | w.im ≠ 0} (fun w => v w 3) z = v z 3 := by
  apply extendFrom_eq (dense_nonreal z)
  exact (analyticAt_pi_iff.mp (hv.holo.analyticAt
    ((isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz)) 3).continuousAt.continuousWithinAt.tendsto

/-- Apply the exterior Cauchy bound to the true physical solution column. -/
theorem exterior_coefficient_bound {p : Beta.Tuple} {t k : ℂ}
    {v : ℂ → Fin 4 → ℂ} {a : Fin 4 → ℂ} (hv : Beta.IsRow p t k a v)
    {R A : ℝ} (hR : 1 < R) (hA : 0 ≤ A)
    (hb : ∀ z : ℂ, R < ‖z‖ → z.im ≠ 0 → ‖z ^ p.n * v z 3‖ ≤ A)
    {c : ℂ} (hc : Tendsto (fun z => z * (z ^ p.n * v z 3))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c)) : ‖c‖ ≤ A * R := by
  classical
  let f : ℂ → ℂ := fun z => z ^ p.n * extendFrom {w : ℂ | w.im ≠ 0} (fun w => v w 3) z
  let U : Set ℂ := {z | R < ‖z‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hfA : ∀ z ∈ U, AnalyticAt ℂ f z := by
    intro z hz
    exact (analyticAt_id.pow p.n).mul (exterior_column_analytic hv z (lt_trans hR hz))
  have hfeq {z : ℂ} (hz : z.im ≠ 0) : f z = z ^ p.n * v z 3 := by
    dsimp [f]; rw [exterior_column_eq hv hz]
  have hfB : ∀ z ∈ U, ‖f z‖ ≤ A := by
    intro z hz
    haveI : NeBot (𝓝 z ⊓ 𝓟 {w : ℂ | w.im ≠ 0}) :=
      mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal z)
    apply le_of_tendsto ((hfA z hz).continuousAt.tendsto.norm.mono_left (show (𝓝 z ⊓ 𝓟 {w : ℂ | w.im ≠ 0}) ≤ 𝓝 z from inf_le_left))
    filter_upwards [Filter.mem_inf_of_left (hU.mem_nhds hz),
      Filter.mem_inf_of_right (show {w : ℂ | w.im ≠ 0} ∈ 𝓟 {w : ℂ | w.im ≠ 0} from Filter.mem_principal_self _)]
      with w hw hwim
    rw [hfeq hwim]
    exact hb w hw hwim
  have hr : 0 < R⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hR)
  have hmap : ∀ w ∈ ball (0 : ℂ) R⁻¹, w ≠ 0 → w⁻¹ ∈ U := by
    intro w hw hw0
    change R < ‖w⁻¹‖
    have hwN : ‖w‖ < R⁻¹ := by simpa [mem_ball, dist_eq_norm] using hw
    simpa only [norm_inv, inv_inv] using (inv_lt_inv₀ (inv_pos.mpr (lt_trans zero_lt_one hR)) (norm_pos_iff.mpr hw0)).mpr hwN
  haveI := exterior_filter_neBot
  have hfc : Tendsto (fun z => z * f z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c) := by
    apply hc.congr'
    filter_upwards [Filter.mem_inf_of_right (show {w : ℂ | w.im ≠ 0} ∈ 𝓟 {w : ℂ | w.im ≠ 0} from Filter.mem_principal_self _)] with z hz
    rw [hfeq hz]
  simpa using coefficient_bound hr hA hmap (fun z hz => (hfA z hz).differentiableAt.differentiableWithinAt) hfB inf_le_left hfc

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
