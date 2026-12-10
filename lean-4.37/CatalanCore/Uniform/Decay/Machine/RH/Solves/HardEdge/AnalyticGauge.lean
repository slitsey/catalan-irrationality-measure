module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Analytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Uniqueness

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric

/-- An analytic derivative and continuous upper boundary value determine an analytic phase germ. -/
theorem analytic_germ_of_upper_derivative {r φ : ℂ → ℂ} {e : ℝ}
    (hr : AnalyticAt ℂ r (e : ℂ))
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hφd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt φ (r z) z) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E e ∧ E e = φ e ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → E z = φ z := by
  obtain ⟨E, hE, hEe, hEd⟩ := SimpleEnd.analytic_primitive_germ hr (φ e)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hφd.and hEd)
  let S := ball (e : ℂ) δ ∩ {z : ℂ | 0 < z.im}
  have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hconn : IsPreconnected S :=
    ((convex_ball (e : ℂ) δ).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have hecl : (e : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have he : (e : ℂ) ∈ closure S := isOpen_ball.inter_closure ⟨mem_ball_self hδ, hecl⟩
  have hpd : ∀ z ∈ S, HasDerivAt φ (r z) z := fun z hz => (hδsub hz.1).1 hz.2
  have hEd' : ∀ z ∈ S, HasDerivAt E (r z) z := fun z hz => (hδsub hz.1).2
  have hid : S.EqOn φ E := by
    apply SimpleEnd.eqOn_of_deriv_eq_at_boundary hS hconn he
      (fun z hz => (hpd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hEd' z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hpd z hz).deriv.trans (hEd' z hz).deriv.symm)
      (hφc.mono (fun z hz => show 0 ≤ z.im from le_of_lt hz.2)) hE.continuousAt.continuousWithinAt hEe.symm
  refine ⟨E, hE, hEe, ?_⟩
  filter_upwards [ball_mem_nhds (e : ℂ) hδ] with z hz
  intro him
  exact (hid ⟨hz, him⟩).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

