module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PrimitiveLimit

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

/-- A nonzero limiting complex derivative gives local injectivity inside the
upper side, even when the boundary point is a radical endpoint. -/
theorem injective_upper_of_derivative_limit {W : ℂ → ℂ} (j : ℝ) {d : ℂ}
    (hW : DifferentiableOn ℂ W upper) (hd : d ≠ 0)
    (hlim : Tendsto (deriv W) (𝓝[upper] (j : ℂ)) (𝓝 d)) :
    ∃ r > 0, InjOn W (ball (j : ℂ) r ∩ upper) := by
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hb : ∀ᶠ w in 𝓝[upper] (j : ℂ), ‖deriv W w-d‖ < ‖d‖/2 := by
    simpa only [mem_ball,dist_eq_norm] using hlim.eventually (ball_mem_nhds d (half_pos hdpos))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hb)
  refine ⟨r,hr,?_⟩
  intro x hx y hy he
  let F : ℂ → ℂ := fun w => W w-d*w
  have hFd : ∀ w ∈ ball (j : ℂ) r ∩ upper, DifferentiableAt ℂ F w := by
    intro w hw
    exact (hW.differentiableAt (upper_open.mem_nhds hw.2)).sub (differentiableAt_id.const_mul d)
  have hbound : ∀ w ∈ ball (j : ℂ) r ∩ upper, ‖deriv F w‖ ≤ ‖d‖/2 := by
    intro w hw
    have hder := ((hW.differentiableAt (upper_open.mem_nhds hw.2)).hasDerivAt.sub
      ((hasDerivAt_id w).const_mul d)).deriv
    change deriv F w = deriv W w-d*1 at hder
    rw [hder,mul_one]
    exact (hball (mem_ball.mp hw.1) hw.2).le
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hFd hbound
    ((convex_ball _ _).inter upper_convex) hx hy
  have heF : F y-F x = -d*(y-x) := by
    dsimp only [F]
    rw [he]
    ring
  rw [heF,norm_mul,norm_neg] at hm
  have hz : ‖y-x‖ = 0 := by nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem injective_upper_of_continuous_phase (η j : ℝ) {W Θ θ : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W upper) (hj : j ≠ 0) (hη : 0 < η)
    (hθ : ContinuousAt θ (j : ℂ)) (heθ : θ =ᶠ[𝓝[upper] (j : ℂ)] Θ)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime η w) (hn : θ j ≠ 0) :
    ∃ r > 0, InjOn W (ball (j : ℂ) r ∩ upper) := by
  have hzp : zPrime η (j : ℂ) ≠ 0 := by
    have he : zPrime η (j : ℂ) = ((η/2*(1+j⁻¹^2) : ℝ) : ℂ) := by simp [zPrime]
    rw [he]
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (mul_pos (half_pos hη) (by nlinarith [sq_nonneg (j⁻¹)]))
  apply injective_upper_of_derivative_limit j hW (mul_ne_zero hn hzp)
  have hh := (hθ.mul (zPrime_analytic_real η hj).continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s := upper))
  apply hh.congr'
  filter_upwards [heθ,self_mem_nhdsWithin] with w hw hwu
  change θ w*zPrime η w = deriv W w
  rw [hw,hder w hwu]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
