module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Infinity

@[expose] public section

set_option autoImplicit false

open Filter Metric Set Topology Bornology

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Vanishing infinity values and a uniform chart bound give a uniform exterior bound. -/
theorem uniformly_small_infty {U : Set ℂ} (hU : U ∈ cobounded ℂ)
    {f : ℕ → ℂ → E} {a : ℕ → E} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinfty : ∀ n, Tendsto (f n) (cobounded ℂ) (𝓝 (a n)))
    (hbound : ∀ n z, z ∈ U → ‖f n z‖ ≤ A) (ha : Tendsto a atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ z : ℂ, R ≤ ‖z‖ → ‖f n z‖ < ε := by
  obtain ⟨r, hr, hrU⟩ := exists_infty_radius hU
  have hinvnorm : Tendsto (fun z : ℂ => ‖z⁻¹‖) (cobounded ℂ) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).norm
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    change ({0} : Set ℂ)ᶜ ∈ cobounded ℂ
    exact isCompact_singleton.isBounded
  have hsmall : ∀ᶠ z : ℂ in cobounded ℂ,
      z ≠ 0 ∧ ‖z⁻¹‖ < r ∧ (2 * A / r) * ‖z⁻¹‖ < ε / 2 := by
    have hlim := hinvnorm.const_mul (2 * A / r)
    simp only [mul_zero] at hlim
    filter_upwards [hne, hinvnorm.eventually (gt_mem_nhds hr),
      hlim.eventually (gt_mem_nhds (half_pos hε))] with z hz0 hzr hze
    exact ⟨hz0, hzr, hze⟩
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hsmall
  refine ⟨R, ?_⟩
  have hanorm : Tendsto (fun n => ‖a n‖) atTop (𝓝 (0 : ℝ)) := by simpa using ha.norm
  filter_upwards [hanorm.eventually (gt_mem_nhds (half_pos hε))] with n hn z hz
  obtain ⟨hz0, hzr, hze⟩ := hR hz
  have hest : ‖f n z - a n‖ ≤ (2 * A) / r * ‖z‖⁻¹ := by
    apply norm_sub_le_at_infty hr (hf n) (hinfty n) hrU _ hz0 hzr
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      simp only [inftyExtension_zero, sub_self, norm_zero]
      positivity
    · rw [inftyExtension_eq hw0]
      exact (norm_sub_le _ _).trans (by
        linarith [hbound n w⁻¹ (hrU w hw hw0), norm_infty_le (hinfty n) hU (hbound n)])
  have htri := norm_le_norm_sub_add (f n z) (a n)
  rw [norm_inv] at hze
  linarith

/-- On a closed smaller chart, local convergence to zero upgrades to uniform convergence,
including its unbounded part, when the infinity values tend to zero. -/
theorem uniform_zero_on_closed {U V : Set ℂ} (hU : IsOpen U) (hUt : U ∈ cobounded ℂ)
    (hV : IsClosed V) (hVU : V ⊆ U)
    {f : ℕ → ℂ → E} {a : ℕ → E} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinfty : ∀ n, Tendsto (f n) (cobounded ℂ) (𝓝 (a n)))
    (hbound : ∀ n z, z ∈ U → ‖f n z‖ ≤ A) (ha : Tendsto a atTop (𝓝 0))
    (hg : TendstoLocallyUniformlyOn f 0 atTop U) : TendstoUniformlyOn f 0 atTop V := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := uniformly_small_infty hUt hA hf hinfty hbound ha hε
  let K := closedBall (0 : ℂ) R ∩ V
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hV
  have hKU : K ⊆ U := inter_subset_right.trans hVU
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hg K hKU hK
  have he := (Metric.tendstoUniformlyOn_iff.mp hconv) ε hε
  filter_upwards [hR, he] with n hn hnc z hz
  by_cases hzR : ‖z‖ ≤ R
  · exact hnc z ⟨by simpa using hzR, hz⟩
  · simpa [dist_eq_norm] using hn z (le_of_lt (lt_of_not_ge hzR))

#print axioms uniform_zero_on_closed

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

