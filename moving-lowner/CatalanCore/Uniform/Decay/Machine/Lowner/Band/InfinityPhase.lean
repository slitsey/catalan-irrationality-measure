module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityRatios
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.LogExtension
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem infinity_phase_extension (d : Data) (h : d.Admissible) {n q : ℕ}
    (hm : InfinityMatching d n q) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧
      K =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => Θ (deck u)) := by
  obtain ⟨A,B,hA,hA0,hB,hB0,hAe,hBe⟩ := infinity_ratio_extensions d h hm
  have hd : DifferentiableOn ℂ (fun u => Θ (deck u)) upper := by
    intro u hu
    exact (((hΘ (deck u) (deck_mem_upper hu)).differentiableAt
      (upper_open.mem_nhds (deck_mem_upper hu))).comp u
      (hasDerivAt_deck hu).differentiableAt).differentiableWithinAt
  apply extend_log_across_real 0 hd (hA.add ((analyticAt_id.pow q).mul hB))
  · change A 0 + 0^q*B 0 ≠ 0
    have hq := hm.q_two
    simpa [zero_pow (by omega : q ≠ 0)] using hA0
  · filter_upwards [hAe,hBe,self_mem_nhdsWithin] with u hAu hBu hu
    change Complex.exp (Θ (deck u)) = A u + u^q*B u
    rw [hexp _ (deck_mem_upper hu),← hAu,← hBu]
    simp only [Data.phaseExp,Data.z_deck,Data.y_deck,Data.piValue_deck,
      numeratorRatio,radicalRatio,add_div,sub_eq_add_neg]

theorem analytic_quadratic_remainder {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0)
    (hK0 : deriv K 0 = 0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ u : ℂ, K u = K 0 + u^2*R u := by
  refine ⟨dslope (dslope K 0) 0,(hK.dslope 0).dslope 0,?_⟩
  intro u
  have h1 := sub_smul_dslope K 0 u
  have h2 := sub_smul_dslope (dslope K 0) 0 u
  simp only [sub_zero,smul_eq_mul,dslope_same,hK0,sub_zero] at h1 h2
  rw [← h2] at h1
  linear_combination -h1

#print axioms infinity_phase_extension
#print axioms analytic_quadratic_remainder

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
