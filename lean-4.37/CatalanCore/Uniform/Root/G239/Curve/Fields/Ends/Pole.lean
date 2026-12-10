module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Reflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Subpole

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric
open CatalanCore.Uniform.Decay.Machine.RH

theorem poleAt_of_reflected_residue {f g : ℂ → ℂ} {e c ρ : ℝ} (hρ : 0 < ρ)
    (hh : DifferentiableOn ℂ (reflectedPair f g) (ball (e : ℂ) ρ \ {(e : ℂ)}))
    (hf : Tendsto (fun z : ℂ => (z - e) * f z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (c : ℂ)))
    (hg : Tendsto (fun z : ℂ => (z - e) * g z) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (c : ℂ))) :
    PoleAt c e f := by
  let Q : ℂ → ℂ := fun z => reflectedPair f g z - (c : ℂ) / (z - e)
  have hQ : DifferentiableOn ℂ Q (ball (e : ℂ) ρ \ {(e : ℂ)}) := by
    apply hh.sub
    apply (differentiableOn_const (c : ℂ)).div (differentiableOn_id.sub_const (e : ℂ))
    intro z hz
    exact sub_ne_zero.mpr (by simpa only [mem_singleton_iff, id_eq] using hz.2)
  have ht : ∀ ε > (0 : ℝ), ∀ᶠ z : ℂ in 𝓝 (e : ℂ), z.im ≠ 0 → ‖(z - e) • Q z‖ ≤ ε := by
    intro ε hε
    have hfu : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), 0 < z.im → ‖(z - e) * f z - c‖ < ε := by
      have he := hf.eventually (ball_mem_nhds (c : ℂ) hε)
      change ∀ᶠ z in (𝓝 (e : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}), (z-e)*f z ∈ ball (c : ℂ) ε at he
      simpa only [eventually_inf_principal, mem_ball, dist_eq_norm, mem_setOf_eq] using he
    have hgu : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), 0 < z.im → ‖(z - e) * g z - c‖ < ε := by
      have he := hg.eventually (ball_mem_nhds (c : ℂ) hε)
      change ∀ᶠ z in (𝓝 (e : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}), (z-e)*g z ∈ ball (c : ℂ) ε at he
      simpa only [eventually_inf_principal, mem_ball, dist_eq_norm, mem_setOf_eq] using he
    have hs : Tendsto (star : ℂ → ℂ) (𝓝 (e : ℂ)) (𝓝 (e : ℂ)) := by
      simpa using continuous_star.tendsto (e : ℂ)
    filter_upwards [hfu, hs.eventually hgu] with z hfz hgz him
    have hze : z - (e : ℂ) ≠ 0 := by
      intro he
      have he' := congrArg Complex.im (sub_eq_zero.mp he)
      exact him (by simpa using he')
    have he : (z - e) • Q z = (z - e) * reflectedPair f g z - c := by
      change (z-e)*(reflectedPair f g z - (c : ℂ)/(z-e)) = _
      field_simp [hze]
      <;> ring
    rw [he]
    rcases lt_or_gt_of_ne him with hz | hz
    · rw [reflectedPair_lower f g hz]
      have hsz : 0 < (star z : ℂ).im := by simpa using neg_pos.mpr hz
      have hid : (z - e) * star (g (star z)) - (c : ℂ) = star (((star z : ℂ) - e) * g (star z) - c) := by simp
      rw [hid, norm_star]
      exact (hgz hsz).le
    · rw [reflectedPair_upper f g hz.le]
      exact (hfz hz).le
  obtain ⟨F,hF,he⟩ := Solves.Marked.subpole_off_real_extension isOpen_ball (by simpa using hρ) hQ ht
  refine ⟨F, (hF.analyticOnNhd isOpen_ball) (e : ℂ) (by simpa using hρ), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz him
  have hzne : z ≠ (e : ℂ) := by simpa only [mem_compl_iff, mem_singleton_iff] using hz
  rw [he z hzne]
  dsimp [Q]
  rw [reflectedPair_upper f g him]
  ring

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
