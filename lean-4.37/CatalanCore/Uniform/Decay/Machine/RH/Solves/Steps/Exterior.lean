module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Pointwise
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.OffReal

@[expose] public section
set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

theorem exterior_jump_column (p : Beta.Tuple) (t k : ℂ) (x : ℝ)
    (hx : x < -1 ∨ 1 < x) (z : ℂ) (v : Fin 4 → ℂ) :
    (v ᵥ* Beta.jump p t k x z) 3 = v 3 := by
  rcases hx with hx | hx
  · simp [Beta.jump, hx, vecMul, dotProduct, Fin.sum_univ_succ]
  · have h1 : ¬x < -1 := by linarith
    have h0 : ¬x < 0 := by linarith
    have h2 : ¬x < 1 := by linarith
    simp [Beta.jump, h1, h0, h2, vecMul, dotProduct, Fin.sum_univ_succ]

/-- The fourth physical column extends analytically through the exterior real rays. -/
theorem exterior_column_analytic {p : Beta.Tuple} {t k : ℂ}
    {v : ℂ → Fin 4 → ℂ} {a : Fin 4 → ℂ} (hv : Beta.IsRow p t k a v) :
    ∀ x ∈ {z : ℂ | 1 < ‖z‖},
      AnalyticAt ℂ (extendFrom {z : ℂ | z.im ≠ 0} (fun z => v z 3)) x := by
  apply analytic_extend_off_real
  intro x hx
  by_cases him : x.im ≠ 0
  · refine ⟨fun z => v z 3, ?_, Filter.Eventually.of_forall (fun _ _ => rfl)⟩
    have h := hv.holo.analyticAt ((isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds him)
    exact analyticAt_pi_iff.mp h 3
  · have him0 : x.im = 0 := not_ne_iff.mp him
    have hxe : x = (x.re : ℂ) := by apply Complex.ext <;> simp [him0]
    have hnorm : ‖x‖ = |x.re| := by simpa only [Complex.norm_real, Real.norm_eq_abs] using congrArg norm hxe
    have hxr : x.re < -1 ∨ 1 < x.re := by
      change 1 < ‖x‖ at hx
      rw [hnorm] at hx
      by_cases h : x.re < 0
      · left; rw [abs_of_neg h] at hx; linarith
      · right; rwa [abs_of_nonneg (le_of_not_gt h)] at hx
    have hn1 : x.re ≠ -1 := by rcases hxr with h | h <;> linarith
    have hn0 : x.re ≠ 0 := by rcases hxr with h | h <;> linarith
    have hp1 : x.re ≠ 1 := by rcases hxr with h | h <;> linarith
    obtain ⟨F, hF, he⟩ := hv.jump x.re hn1 hn0 hp1
    refine ⟨fun z => F z 3, ?_, ?_⟩
    · rw [hxe]
      exact analyticAt_pi_iff.mp hF 3
    · rw [hxe]
      filter_upwards [he] with z hz hzim
      rcases lt_or_gt_of_ne hzim with hzneg | hzpos
      · have hh := congrFun (hz.2 hzneg) 3
        rwa [exterior_jump_column p t k x.re hxr z (v z)] at hh
      · exact congrFun (hz.1 hzpos) 3

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
