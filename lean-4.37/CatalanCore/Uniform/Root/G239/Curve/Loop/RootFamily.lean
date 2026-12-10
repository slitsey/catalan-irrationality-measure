module

public import CatalanCore.Uniform.Root.G239.Curve.Approximation
public import CatalanCore.Uniform.Root.G239.Curve.Continuous

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set
open CatalanCore.Uniform.Root.G239.Curve

/-- Uniform quartic correction on a fixed disc, including degenerate leading coefficients. -/
theorem continuous_quartic_correction
    {T : Type*} [TopologicalSpace T]
    (A B C D E : T → ℂ) (r : ℝ) (K : NNReal)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (hE : Continuous E)
    (hr : 0 ≤ r) (hBn : ∀ t, B t ≠ 0) (hK : K < 1)
    (hbound : ∀ t, 2*‖C t‖*r+3*‖D t‖*r^2+4*‖E t‖*r^3 ≤ (K:ℝ)*‖B t‖)
    (hres : ∀ t, ‖A t/B t‖ ≤ (1-(K:ℝ))*r) :
    ∃ u : T → ℂ, Continuous u ∧
      (∀ t, ‖u t‖ ≤ r) ∧
      (∀ t, A t+B t*u t+C t*u t^2+D t*u t^3+E t*u t^4=0) ∧
      (∀ t, ‖u t‖ ≤ ‖A t/B t‖/(1-(K:ℝ))) ∧
      (∀ t z, ‖z‖ ≤ r → A t+B t*z+C t*z^2+D t*z^3+E t*z^4=0 → z=u t) := by
  classical
  choose u hu hzero herr using fun t =>
    exists_quartic_root (A t) (B t) (C t) (D t) (E t) r K hr (hBn t) hK
      (hbound t) (hres t)
  let Q : T → ℂ → ℂ := fun t z => A t+B t*z+C t*z^2+D t*z^3+E t*z^4
  let F : T → ℂ → ℂ := fun t z => z-Q t z/B t
  have hLip : ∀ t, LipschitzOnWith K (F t) (Metric.closedBall 0 r) := fun t =>
    quartic_newton_lipschitz (A t) (B t) (C t) (D t) (E t) r K (hBn t) (hbound t)
  have hmem : ∀ t, u t ∈ Metric.closedBall (0:ℂ) r := fun t => by simpa using hu t
  have hfix : ∀ t, F t (u t)=u t := fun t => by simp [F,Q,hzero t]
  have hcont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro t
    apply continuousAt_of_fixed_points F u (Metric.closedBall 0 r) K t hK hLip hmem hfix
    exact (continuous_const.sub
      (((((hA.add (hB.mul continuous_const)).add (hC.mul continuous_const)).add
        (hD.mul continuous_const)).add (hE.mul continuous_const)).div hB hBn)).continuousAt
  refine ⟨u,hcont,hu,hzero,herr,?_⟩
  intro t z hz hroot
  exact root_unique_of_newton_contraction (Q t) 0 (B t) z (u t) r K hK (hLip t)
    (by simpa using hz) (hmem t) hroot (hzero t)

#print axioms continuous_quartic_correction
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
