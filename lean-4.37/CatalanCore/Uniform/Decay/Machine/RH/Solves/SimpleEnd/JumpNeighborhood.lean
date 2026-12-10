module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.JumpAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawFrame

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric
open scoped Matrix.Norms.Operator

theorem eventual_side {e a : ℝ} (hne : e ≠ a) :
    ∀ᶠ x : ℝ in 𝓝 e, (x < a ↔ e < a) := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [gt_mem_nhds h] with x hx
    exact iff_of_true hx h
  · filter_upwards [lt_mem_nhds h] with x hx
    exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr h.le)

theorem raw_jump_stable (p : Beta.Tuple) (t k : ℂ) {e : ℝ}
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∀ᶠ z : ℂ in 𝓝 (e : ℂ), ∀ w : ℂ, Beta.jump p t k z.re w = Beta.jump p t k e w := by
  have ht : Tendsto (fun z : ℂ => z.re) (𝓝 (e : ℂ)) (𝓝 e) :=
    Complex.continuous_re.tendsto (e : ℂ)
  filter_upwards [ht.eventually (eventual_side hem), ht.eventually (eventual_side he0),
    ht.eventually (eventual_side he1)] with z hzneg hz₀ hz₁
  intro w
  simp only [Beta.jump, hzneg, hz₀, hz₁]

set_option maxHeartbeats 600000 in
theorem exact_frame_neighborhood (p : Beta.Tuple) (t k : ℂ) {e : ℝ} {H : ℂ → Mat}
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hH : AnalyticAt ℂ H (e : ℂ)) (hHu : IsUnit (H e)) :
    ∃ r > (0 : ℝ), ExactFrame (ball (e : ℂ) r) p t k (rawFrame H (Beta.jump p t k e)) := by
  have hJ := raw_jump_analytic p t k hem he0 he1
  obtain ⟨rH, hrH, hHball⟩ := hH.exists_ball_analyticOnNhd
  obtain ⟨rJ, hrJ, hJball⟩ := hJ.exists_ball_analyticOnNhd
  have heneg : (e : ℂ) ≠ -1 := by exact_mod_cast hem
  have he₀ : (e : ℂ) ≠ 0 := by exact_mod_cast he0
  have he₁ : (e : ℂ) ≠ 1 := by exact_mod_cast he1
  have hreg : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1 := by
    filter_upwards [isOpen_ne.mem_nhds heneg, isOpen_ne.mem_nhds he₀,
      isOpen_ne.mem_nhds he₁] with z hm h0 h1
    exact ⟨hm, h0, h1⟩
  have hN : ∀ᶠ z : ℂ in 𝓝 (e : ℂ),
      AnalyticAt ℂ H z ∧ AnalyticAt ℂ (Beta.jump p t k e) z ∧ IsUnit (H z) ∧
      (z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1) ∧
      (∀ w : ℂ, Beta.jump p t k z.re w = Beta.jump p t k e w) := by
    filter_upwards [ball_mem_nhds (e : ℂ) hrH, ball_mem_nhds (e : ℂ) hrJ,
      hH.continuousAt.eventually (Units.isOpen.mem_nhds hHu), hreg,
      raw_jump_stable p t k hem he0 he1] with z hzH hzJ hzu hzr hzs
    exact ⟨hHball z hzH, hJball z hzJ, hzu, hzr, hzs⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨r, hr, rawFrame_exact isOpen_ball ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro hz; exact (hsub hz).2.2.2.1.1 rfl
    · intro hz; exact (hsub hz).2.2.2.1.2.1 rfl
    · intro hz; exact (hsub hz).2.2.2.1.2.2 rfl
  · exact fun z hz => (hsub hz).1
  · exact fun z hz => (hsub hz).2.1
  · exact fun z hz => (hsub hz).2.2.1
  · exact fun z _ => raw_jump_unit p t k e z
  · intro x hx
    exact Eventually.of_forall (fun z => by simpa only [Complex.ofReal_re] using ((hsub hx).2.2.2.2 z).symm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
