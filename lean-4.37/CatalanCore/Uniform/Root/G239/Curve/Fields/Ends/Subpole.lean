module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Pole

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric
open CatalanCore.Uniform.Decay.Machine.RH

theorem reflected_subpole_extension {f : ℂ → ℂ} {e c ρ : ℝ} (hρ : 0 < ρ) (hc : |c| = 1)
    (hh : DifferentiableOn ℂ (reflectedPair f (fun z => (c : ℂ) * f z)) (ball (e : ℂ) ρ \ {(e : ℂ)}))
    (ht : Tendsto (fun z : ℂ => (z - e) * f z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 0)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im → f z = F z := by
  have hb : ∀ ε > (0 : ℝ), ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z.im ≠ 0 →
      ‖(z - e) • reflectedPair f (fun w => (c : ℂ) * f w) z‖ ≤ ε := by
    intro ε hε
    have hu : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), 0 < z.im → ‖(z - e) * f z‖ ≤ ε := by
      have he := ht.eventually (ball_mem_nhds (0 : ℂ) hε)
      change ∀ᶠ z in (𝓝 (e : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}), (z-e)*f z ∈ ball (0 : ℂ) ε at he
      rw [eventually_inf_principal] at he
      filter_upwards [he] with z hz him
      have hh : ‖(z-e) * f z‖ < ε := by simpa only [mem_ball, dist_zero_right] using hz him
      exact hh.le
    have hs : Tendsto (star : ℂ → ℂ) (𝓝 (e : ℂ)) (𝓝 (e : ℂ)) := by
      simpa using continuous_star.tendsto (e : ℂ)
    filter_upwards [hu, hs.eventually hu] with z huz hsz him
    change ‖(z-e) * reflectedPair f (fun w => (c : ℂ) * f w) z‖ ≤ ε
    rcases lt_or_gt_of_ne him with hz | hz
    · rw [reflectedPair_lower _ _ hz]
      have he : ‖(z-e) * star ((c : ℂ) * f (star z))‖ = ‖((star z : ℂ)-e) * f (star z)‖ := by
        rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc, one_mul, norm_mul]
        have ha : ‖(star z : ℂ) - e‖ = ‖z - e‖ := by
          rw [← show star (z - (e : ℂ)) = (star z : ℂ) - e by simp, norm_star]
        rw [ha]
      rw [he]
      exact hsz (by simpa using neg_pos.mpr hz)
    · rw [reflectedPair_upper _ _ hz.le]
      exact huz hz
  obtain ⟨F,hF,he⟩ := Solves.Marked.subpole_off_real_extension isOpen_ball (by simpa using hρ) hh hb
  refine ⟨F, (hF.analyticOnNhd isOpen_ball) (e : ℂ) (by simpa using hρ), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz him
  rw [he z (by simpa only [mem_compl_iff,mem_singleton_iff] using hz), reflectedPair_upper _ _ him]

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
