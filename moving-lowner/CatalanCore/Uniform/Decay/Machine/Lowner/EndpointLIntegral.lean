module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointInteraction
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter CatalanCore.Decay.WeakGas
open scoped ENNReal

theorem weighted_interaction_endpoint_lintegral (K : ℕ) (b : ℂ) {R L M : ℝ} (hR : 0 ≤ R)
    (V : ℂ → ℝ) (hV : Continuous V)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, V (b+(t : ℂ)*Complex.I) ≤ M)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ K*n →
      ∀ q : I → ℂ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ a : ℝ, L ≤ a →
      ENNReal.ofReal (Real.exp (-(n : ℝ)*a) *
        interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ)) (fun _ i => i.elim z q)) ≤
      ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2)) * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ))
          (fun _ i => i.elim (b+(t : ℂ)*Complex.I) q) *
          Real.exp (-(n : ℝ)*V (b+(t : ℂ)*Complex.I))) := by
  filter_upwards [weighted_interaction_endpoint_eventually K b hR V hV hM hε] with n hn
  intro I hFI hDI hc q z hz a ha
  have hp := ENNReal.ofReal_le_ofReal (hn I hc q z hz a ha)
  have hcont : Continuous (fun t : ℝ =>
      interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ))
        (fun _ i => i.elim (b+(t : ℂ)*Complex.I) q) *
          Real.exp (-(n : ℝ)*V (b+(t : ℂ)*Complex.I))) := by
    simp_rw [unit_interaction_option_polynomial]
    fun_prop
  rw [ENNReal.ofReal_mul (Real.exp_pos (ε*(n : ℝ)^2)).le,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_of_all _ fun t => mul_nonneg (interaction_nonneg _ _) (Real.exp_pos _).le)] at hp
  exact hp

#print axioms weighted_interaction_endpoint_lintegral
end CatalanCore.Uniform.Decay.Machine.Lowner

