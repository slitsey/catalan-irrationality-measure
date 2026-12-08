module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Boundary
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Metric Topology CoverAux

/-- Continuous boundary continuation of the marked logarithm only needs a
nonzero continuous boundary value of its exponential. This includes radical endpoints. -/
theorem extend_log_continuously_real {Θ F : ℂ → ℂ} (j : ℝ)
    (hΘ : ContinuousOn Θ upper) (hF : ContinuousOn F upper)
    (hFj : ContinuousAt F (j : ℂ)) (hg : F j ≠ 0)
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), Complex.exp (Θ w) = F w) :
    ∃ K : ℂ → ℂ, ContinuousAt K (j : ℂ) ∧ K =ᶠ[𝓝[upper] (j : ℂ)] Θ := by
  let L : ℂ → ℂ := fun w => Complex.log (F w/F j)
  have hu : F j/F j ∈ slitPlane := by rw [div_self hg]; simp [slitPlane]
  have hratio := hFj.div_const (F j)
  have hloc := (hratio.eventually (isOpen_slitPlane.mem_nhds hu)).and
    (eventually_nhdsWithin_iff.mp he)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let w₀ : ℂ := (j : ℂ)+((r/2 : ℝ) : ℂ)*I
  have hw₀u : w₀ ∈ upper := by
    change 0 < ((j : ℂ)+((r/2 : ℝ) : ℂ)*I).im
    simpa using half_pos hr
  have hw₀b : w₀ ∈ ball (j : ℂ) r := by
    simp only [w₀,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_I,mul_one,abs_of_pos (half_pos hr)]
    linarith
  have hLexp : ∀ w ∈ ball (j : ℂ) r, Complex.exp (L w) = F w/F j := by
    intro w hw
    exact Complex.exp_log (slitPlane_ne_zero (hball (mem_ball.mp hw)).1)
  let K : ℂ → ℂ := fun w => L w+(Θ w₀-L w₀)
  have hK0 : K w₀ = Θ w₀ := by dsimp only [K]; ring
  have hKexp : ∀ w ∈ ball (j : ℂ) r, Complex.exp (K w) = F w := by
    intro w hw
    have hFw₀ : F w₀ ≠ 0 := by
      intro hz
      have hn := slitPlane_ne_zero (hball (mem_ball.mp hw₀b)).1
      exact hn (by rw [hz,zero_div])
    dsimp only [K]
    rw [Complex.exp_add,Complex.exp_sub,hLexp w hw,hLexp w₀ hw₀b,
      (hball (mem_ball.mp hw₀b)).2 hw₀u]
    field_simp
  have hLc : ContinuousOn L (ball (j : ℂ) r ∩ upper) := by
    apply ((hF.mono inter_subset_right).div_const (F j)).clog
    intro w hw
    exact (hball (mem_ball.mp hw.1)).1
  have hEq : EqOn K Θ (ball (j : ℂ) r ∩ upper) := by
    apply (hLc.add continuousOn_const).eqOn_of_eqOn_exp_comp (hΘ.mono inter_subset_right)
      ((convex_ball _ _).inter upper_convex).isPreconnected
      (fun w hw => ?_) ⟨hw₀b,hw₀u⟩ hK0
    change Complex.exp (K w) = Complex.exp (Θ w)
    exact (hKexp w hw.1).trans ((hball (mem_ball.mp hw.1)).2 hw.2).symm
  refine ⟨K,(hratio.clog hu).add continuousAt_const,?_⟩
  have hb : ∀ᶠ w in 𝓝 (j : ℂ), w ∈ ball (j : ℂ) r :=
    isOpen_ball.mem_nhds (mem_ball_self hr)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hwu
  exact hEq ⟨hw,hwu⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
