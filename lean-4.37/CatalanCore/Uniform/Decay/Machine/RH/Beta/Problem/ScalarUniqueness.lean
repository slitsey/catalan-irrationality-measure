module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueScalar
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.DenseBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Bornology Asymptotics Metric

theorem offReal_eq_zero_of_germs {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | z.im ≠ 0})
    (hboundary : ∀ x : ℝ, x ≠ -1 → x ≠ 0 → x ≠ 1 →
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
        ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → f z = F z)
    (hpole : ∀ c : ℝ, c = -1 ∨ c = 0 ∨ c = 1 →
      Tendsto (fun z : ℂ => (z - (c : ℂ)) * f z)
        (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0))
    (hinfty : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0)) :
    ∀ z : ℂ, z.im ≠ 0 → f z = 0 := by
  have hends (c : ℝ) (hc : c = -1 ∨ c = 0 ∨ c = 1) :
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c : ℂ) ∧
        ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → f z = F z := by
    apply analytic_germ_of_offReal_pole_vanish hf isOpen_ball
      (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) _ (hpole c hc)
    intro x hx hxc
    have hx' : |x - c| < (1 / 2 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx
    obtain ⟨hn, h0, h1⟩ := endpoint_ball_regular hc hx' hxc
    exact hboundary x hn h0 h1
  let E : ℂ → ℂ := extendFrom {z : ℂ | z.im ≠ 0} f
  have hE : Differentiable ℂ E := by
    apply differentiableOn_univ.mp
    apply differentiableOn_offReal_extension hf isOpen_univ
    intro x _
    by_cases hn : x = -1
    · exact hends x (Or.inl hn)
    by_cases h0 : x = 0
    · exact hends x (Or.inr (Or.inl h0))
    by_cases h1 : x = 1
    · exact hends x (Or.inr (Or.inr h1))
    exact hboundary x hn h0 h1
  have hzero : Tendsto E (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    apply hinfty.congr'
    have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
      simp only [eventually_inf_principal]
      exact Eventually.of_forall (fun z hz => hz)
    filter_upwards [him] with z hz
    exact (extendFrom_offReal_eq hf hz).symm
  have hsmall : E =o[cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}] (fun _ : ℂ => (1 : ℂ)) :=
    (isLittleO_one_iff ℂ).mpr hzero
  have hsmall' := isLittleO_cobounded_of_offReal hE.continuous continuous_const hsmall
  have hall : Tendsto E (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using (isLittleO_one_iff ℂ).mp hsmall'
  intro z hz
  exact (extendFrom_offReal_eq hf hz).symm.trans (hE.apply_eq_of_tendsto_cocompact z hall)

#print axioms offReal_eq_zero_of_germs

end CatalanCore.Uniform.Decay.Machine.RH.Beta
