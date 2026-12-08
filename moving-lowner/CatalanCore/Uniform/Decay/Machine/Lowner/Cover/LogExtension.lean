module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.EndLocal

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter Metric
open scoped Topology

private theorem upper_ball_nonempty (j : ℝ) {r : ℝ} (hr : 0 < r) :
    (ball (j : ℂ) r ∩ upper).Nonempty := by
  refine ⟨(j : ℂ) + ((r/2 : ℝ) : ℂ)*I, ?_, ?_⟩
  · simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (half_pos hr)]
    linarith
  · change 0 < ((j : ℂ) + ((r/2 : ℝ) : ℂ)*I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact half_pos hr

/-- A holomorphic phase extends analytically across a real boundary point whenever its
exponential has a nonvanishing analytic continuation there. No boundary phase is assumed. -/
theorem extend_log_across_real {Θ G : ℂ → ℂ} (j : ℝ)
    (hΘ : DifferentiableOn ℂ Θ upper) (hG : AnalyticAt ℂ G (j : ℂ)) (hg : G j ≠ 0)
    (he : ∀ᶠ w in 𝓝[upper] (j : ℂ), Complex.exp (Θ w) = G w) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (j : ℂ) ∧ K =ᶠ[𝓝[upper] (j : ℂ)] Θ := by
  have he' := eventually_nhdsWithin_iff.mp he
  have hloc := (hG.eventually_analyticAt.and (hG.continuousAt.eventually_ne hg)).and he'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hd : DifferentiableOn ℂ G (ball (j : ℂ) r) :=
    fun w hw => ((hball (mem_ball.mp hw)).1.1.differentiableAt).differentiableWithinAt
  have hn : (0 : ℂ) ∉ G '' ball (j : ℂ) r := by
    rintro ⟨w, hw, heq⟩
    exact (hball (mem_ball.mp hw)).1.2 heq
  have hsc : IsSimplyConnected (ball (j : ℂ) r) := by
    have : ContractibleSpace (ball (j : ℂ) r) := Metric.contractibleSpace_ball hr
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hLe⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hd hn
  obtain ⟨w₀, hw₀b, hw₀u⟩ := upper_ball_nonempty j hr
  let K : ℂ → ℂ := fun w => L w + (Θ w₀ - L w₀)
  have hKd : DifferentiableOn ℂ K (ball (j : ℂ) r) := hL.add_const _
  have hK0 : K w₀ = Θ w₀ := by dsimp only [K]; ring
  have h0 : Complex.exp (Θ w₀) = G w₀ := (hball (mem_ball.mp hw₀b)).2 hw₀u
  have hL0 : Complex.exp (L w₀) = G w₀ := hLe hw₀b
  have hKn : Complex.exp (Θ w₀ - L w₀) = 1 := by
    rw [Complex.exp_sub, h0, hL0, div_self ((hball (mem_ball.mp hw₀b)).1.2)]
  have hKe : ∀ w ∈ ball (j : ℂ) r, Complex.exp (K w) = G w := by
    intro w hw
    dsimp only [K]
    rw [Complex.exp_add, hKn, mul_one]
    exact hLe hw
  have hEq : EqOn K Θ (ball (j : ℂ) r ∩ upper) := by
    apply (hKd.continuousOn.mono inter_subset_left).eqOn_of_eqOn_exp_comp
      (hΘ.continuousOn.mono inter_subset_right) ((convex_ball _ _).inter upper_convex).isPreconnected
      (fun w hw => ?_) ⟨hw₀b, hw₀u⟩ hK0
    change Complex.exp (K w) = Complex.exp (Θ w)
    exact (hKe w hw.1).trans ((hball (mem_ball.mp hw.1)).2 hw.2).symm
  refine ⟨K, hKd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr)), ?_⟩
  have hb : ∀ᶠ w in 𝓝 (j : ℂ), w ∈ ball (j : ℂ) r := isOpen_ball.mem_nhds (mem_ball_self hr)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hwb hwu
  exact hEq ⟨hwb, hwu⟩

#print axioms extend_log_across_real

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

