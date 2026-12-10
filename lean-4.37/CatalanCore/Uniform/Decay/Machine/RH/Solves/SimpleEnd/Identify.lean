module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Phase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Uniqueness

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

theorem phase_eq_localPhase {b φ : ℂ → ℂ} {e r : ℝ} (hr : 0 < r)
    (hb : AnalyticOnNhd ℂ b (ball (e : ℂ) r))
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hφ0 : φ e = 0)
    (hφd : ∀ z ∈ ball (e : ℂ) r ∩ {z : ℂ | 0 < z.im},
      HasDerivAt φ (2 * b z * (z - e) ^ (1 / 2 : ℂ)) z) :
    (ball (e : ℂ) r ∩ {z : ℂ | 0 < z.im}).EqOn φ (localPhase b e) := by
  let S := ball (e : ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hconn : IsPreconnected S :=
    ((convex_ball (e : ℂ) r).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have hecl : (e : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have he : (e : ℂ) ∈ closure S :=
    isOpen_ball.inter_closure ⟨mem_ball_self hr, hecl⟩
  have hSsub : S ⊆ {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    change z ∈ ball (e : ℂ) r ∧ 0 < z.im at hz
    change 0 ≤ z.im
    exact hz.2.le
  have hld : ∀ z ∈ S,
      HasDerivAt (localPhase b e) (2 * b z * (z - e) ^ (1 / 2 : ℂ)) z := by
    intro z hz
    apply localPhase_hasDerivAt hb hz.1
    rw [Complex.mem_slitPlane_iff]
    right
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using ne_of_gt hz.2
  apply eqOn_of_deriv_eq_at_boundary hS hconn he
    (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hld z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hφd z hz).deriv.trans (hld z hz).deriv.symm)
    (hφc.mono hSsub)
    (localPhase_continuousAt (hb e (mem_ball_self hr))).continuousWithinAt
  rw [hφ0, localPhase_center]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
