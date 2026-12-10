module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

theorem analytic_root_germ {F : ℂ → ℂ} {e c : ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F e) (hn : n ≠ 0) (hF0 : F e ≠ 0) (hc : c ^ n = F e) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q e ∧ q e = c ∧ ∀ᶠ z in 𝓝 e, q z ^ n = F z := by
  let u : ℂ → ℂ := fun z => F z / F e
  let q : ℂ → ℂ := fun z => c * exp ((n : ℂ)⁻¹ * log (u z))
  have hu : AnalyticAt ℂ u e := hF.div_const
  have hue : u e = 1 := div_self hF0
  have hq : AnalyticAt ℂ q e :=
    analyticAt_const.mul (analyticAt_const.mul (hu.clog (by rw [hue]; simp))).cexp
  have hqe : q e = c := by simp [q, hue]
  have hu0 : ∀ᶠ z in 𝓝 e, u z ≠ 0 := hu.continuousAt.eventually_ne (by rw [hue]; norm_num)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨q, hq, hqe, ?_⟩
  filter_upwards [hu0] with z hz
  dsimp only [q]
  rw [mul_pow, ← Complex.exp_natCast_mul]
  have he : (n : ℂ) * ((n : ℂ)⁻¹ * log (u z)) = log (u z) := by field_simp
  rw [he, Complex.exp_log hz, hc]
  dsimp only [u]
  field_simp

theorem analytic_primitive_germ {r : ℂ → ℂ} {e : ℂ}
    (hr : AnalyticAt ℂ r e) (value : ℂ) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A e ∧ A e = value ∧
      ∀ᶠ z in 𝓝 e, HasDerivAt A (r z) z := by
  obtain ⟨δ, hδ, hball⟩ := hr.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ r (ball e δ) := hball.differentiableOn
  obtain ⟨A, hAe, hAd⟩ := hd.isExactOn_ball.with_val_at e value
  have hA : DifferentiableOn ℂ A (ball e δ) :=
    fun z hz => (hAd z hz).differentiableAt.differentiableWithinAt
  refine ⟨A, hA.analyticAt (ball_mem_nhds e hδ), hAe, ?_⟩
  filter_upwards [ball_mem_nhds e hδ] with z hz
  exact hAd z hz

theorem square_roots_agree_near {g q : ℂ → ℂ} {e : ℂ} {S : Set ℂ}
    (hg : ContinuousWithinAt g S e) (hq : ContinuousWithinAt q S e)
    (h0 : g e = q e) (hne : q e ≠ 0)
    (hsq : ∀ᶠ z in 𝓝[S] e, g z ^ 2 = q z ^ 2) :
    ∀ᶠ z in 𝓝[S] e, g z = q z := by
  have hlim := hg.tendsto.add hq.tendsto
  have hs0 : g e + q e ≠ 0 := by rw [h0]; simpa [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hne
  have hsum : ∀ᶠ z in 𝓝[S] e, g z + q z ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds hs0)
  filter_upwards [hsq, hsum] with z hz hsum
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with he | he
  · exact he
  · exact False.elim (hsum (by rw [he]; simp))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
