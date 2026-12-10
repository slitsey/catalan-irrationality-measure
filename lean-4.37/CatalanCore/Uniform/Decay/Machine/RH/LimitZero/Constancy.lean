module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Bounded

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set Bornology

/-- Bounded analytic norms given only off the real line are constant there if the
interval continuations preserve their norms and only finitely many ends are excluded. -/
theorem eq_off_real_of_locally_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (K : Finset ℂ) (u : ℂ → ℝ)
    (hK : ∀ p ∈ K, p.im = 0)
    (hloc : ∀ x ∉ K, ∃ f : ℂ → E, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, y.im ≠ 0 → u y = ‖f y‖)
    (hends : ∀ p ∈ K, ∃ C : ℝ, ∀ᶠ y in 𝓝 p, y.im ≠ 0 → u y ≤ C)
    (hinfty : ∃ C : ℝ, ∀ᶠ y in cobounded ℂ, y.im ≠ 0 → u y ≤ C) :
    ∀ z : ℂ, z.im ≠ 0 → ∀ w : ℂ, w.im ≠ 0 → u z = u w := by
  classical
  have hb : ∃ C : ℝ, ∀ y : ℂ, y.im ≠ 0 → u y ≤ C := by
    apply bounded_of_locally_bounded_of_bounded_at_infty {y : ℂ | y.im ≠ 0} u _ hinfty
    intro x
    by_cases hx : x ∈ K
    · exact hends x hx
    obtain ⟨f, hf, hfu⟩ := hloc x hx
    let C := ‖f x‖ + 1
    have hC : ∀ᶠ y in 𝓝 x, ‖f y‖ < C :=
      hf.continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one _))
    refine ⟨C, ?_⟩
    filter_upwards [hfu, hC] with y hy hyC hynon
    exact (hy hynon).trans_le hyC.le
  obtain ⟨C, hC⟩ := hb
  let H : ℂ → ℝ := fun x => limUnder (𝓝[{y : ℂ | y.im ≠ 0}] x) u
  have hHloc : ∀ x ∉ K, ∃ f : ℂ → E, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, H y = ‖f y‖ :=
    fun x hx => limUnder_locally_norm (hloc x hx)
  have hlim (x : ℂ) (hx : x ∉ K) : ∃ t : ℝ, Tendsto u (𝓝[{y : ℂ | y.im ≠ 0}] x) (𝓝 t) := by
    obtain ⟨f, hf, hfu⟩ := hloc x hx
    have heq : u =ᶠ[𝓝[{y : ℂ | y.im ≠ 0}] x] (fun y => ‖f y‖) :=
      eventually_nhdsWithin_iff.mpr hfu
    exact ⟨‖f x‖, (hf.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm⟩
  have hHb : ∃ M : ℝ, ∀ x ∉ K, H x ≤ M := by
    refine ⟨C, fun x hx => ?_⟩
    haveI : NeBot (𝓝[{y : ℂ | y.im ≠ 0}] x) := mem_closure_iff_nhdsWithin_neBot.mp (dense_nonreal x)
    obtain ⟨t, ht⟩ := hlim x hx
    change limUnder _ u ≤ C
    rw [ht.limUnder_eq]
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall hC)
  have hH := eq_of_bounded_of_locally_norm K H hHloc hHb
  have hnot (z : ℂ) (hz : z.im ≠ 0) : z ∉ K := fun h => hz (hK z h)
  have heq (z : ℂ) (hz : z.im ≠ 0) : H z = u z := by
    obtain ⟨f, hf, hfu⟩ := hloc z (hnot z hz)
    have hne : IsOpen {y : ℂ | y.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    have heq : u =ᶠ[𝓝 z] (fun y => ‖f y‖) := by
      filter_upwards [hfu, hne.mem_nhds hz] with y hy hynon
      exact hy hynon
    exact limUnder_nonreal_eq hz (hf.continuousAt.norm.congr_of_eventuallyEq heq)
  intro z hz w hw
  rw [← heq z hz, ← heq w hw]
  exact hH z (hnot z hz) w (hnot w hw)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero
