module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootStrict
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootFamily
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

theorem chart_newton_bounds (A B C D E J : ℂ)
    (hA : ‖J*A‖≤1/10000000) (hB : ‖1-J*B‖≤1/100)
    (hC : ‖J*C‖≤11) (hD : ‖J*D‖≤5) (hE : ‖J*E‖≤1) :
    B≠0 ∧ ‖A/B‖<(1/2:ℝ)*(1/1000000) ∧
      2*‖C‖*(1/10000)+3*‖D‖*(1/10000)^2+4*‖E‖*(1/10000)^3≤(1/2:ℝ)*‖B‖ := by
  have hl : (1/2:ℝ)≤‖J*B‖ := by
    have hh := norm_add_le (1-J*B) (J*B)
    rw [show (1-J*B)+(J*B)=(1:ℂ) by ring,norm_one] at hh
    linarith
  have hb := newton_bounds_of_scaled_coefficients A B C D E J (1/10000) (1/2)
    (by norm_num) (by norm_num) hl (by linarith) (by norm_num at *; linarith)
  exact ⟨hb.1,norm_residual_lt_of_scaled A B J (1/1000000) (1/2)
    (by norm_num) (by norm_num) hl (by linarith),hb.2.2⟩

theorem exists_continuous_chart_correction {T : Type*} [TopologicalSpace T]
    (A B C D E : T → ℂ)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (hE : Continuous E)
    (hb : ∀ t, B t≠0 ∧ ‖A t/B t‖<(1/2:ℝ)*(1/1000000) ∧
      2*‖C t‖*(1/10000)+3*‖D t‖*(1/10000)^2+4*‖E t‖*(1/10000)^3≤(1/2:ℝ)*‖B t‖) :
    ∃ u : T → ℂ, Continuous u ∧ (∀ t, ‖u t‖<1/1000000) ∧
      (∀ t, A t+B t*u t+C t*u t^2+D t*u t^3+E t*u t^4=0) ∧
      ∀ t z, ‖z‖≤1/10000 → A t+B t*z+C t*z^2+D t*z^3+E t*z^4=0 → z=u t := by
  obtain ⟨u,hu,hsize,hzero,herror,huniq⟩ := continuous_quartic_correction A B C D E
    (1/10000) (1/2:NNReal) hA hB hC hD hE (by norm_num) (fun t => (hb t).1)
    (by norm_num) (fun t => (hb t).2.2) (fun t => by
      have hh := (hb t).2.1
      norm_num at hh ⊢
      linarith)
  refine ⟨u,hu,fun t => ?_,hzero,huniq⟩
  have he := herror t
  have hh := (hb t).2.1
  norm_num at he hh ⊢
  linarith

#print axioms chart_newton_bounds
#print axioms exists_continuous_chart_correction
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
