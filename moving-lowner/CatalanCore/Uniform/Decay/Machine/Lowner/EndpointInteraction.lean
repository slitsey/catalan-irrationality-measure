module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointCost
public import CatalanCore.Uniform.Decay.Machine.Lowner.InteractionPolynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter CatalanCore.Decay.WeakGas

theorem weighted_interaction_endpoint_eventually (K : ℕ) (b : ℂ) {R L M : ℝ} (hR : 0 ≤ R)
    (V : ℂ → ℝ) (hV : Continuous V)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, V (b + (t : ℂ) * Complex.I) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ K*n →
      ∀ q : I → ℂ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ a : ℝ, L ≤ a →
      Real.exp (-(n : ℝ)*a) *
        interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ)) (fun _ i => i.elim z q) ≤
      Real.exp (ε*(n : ℝ)^2) * ∫ t in Icc (0 : ℝ) 1,
        interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ))
          (fun _ i => i.elim (b+(t : ℂ)*Complex.I) q) *
          Real.exp (-(n : ℝ)*V (b+(t : ℂ)*Complex.I)) := by
  filter_upwards [weighted_endpoint_eventually K b hR V hV hM hε] with n hn
  intro I hFI hDI hcard q z hz a ha
  let C := interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => q)
  have hC : 0 ≤ C := interaction_nonneg _ _
  have hp := hn (Fintype.card I) hcard (interactionPolynomial q)
    (interactionPolynomial_degree q) z hz a ha
  have hh := mul_le_mul_of_nonneg_right hp hC
  simp_rw [unit_interaction_option_polynomial]
  rw [show (∫ t in Icc (0 : ℝ) 1,
      ‖(interactionPolynomial q).eval (b+(t : ℂ)*Complex.I)‖^2*C*
        Real.exp (-(n : ℝ)*V (b+(t : ℂ)*Complex.I))) =
      (∫ t in Icc (0 : ℝ) 1,
      ‖(interactionPolynomial q).eval (b+(t : ℂ)*Complex.I)‖^2*
        Real.exp (-(n : ℝ)*V (b+(t : ℂ)*Complex.I)))*C by
    rw [← integral_mul_const]; congr 1; funext t; ring]
  nlinarith only [hh]

#print axioms weighted_interaction_endpoint_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
