module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture.Kernel
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture
open MeasureTheory
open scoped ENNReal BigOperators Classical

 theorem replacement_with_product {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (μ : Measure X) (G : (I → X) → ℝ≥0∞) (hG : Measurable G)
    (h : X → ℝ≥0∞) (hh : Measurable h) (hh1 : ∀ x,1≤h x)
    (w A L : ℝ≥0∞) (u : I → X) (i : I) (a : X) (ha : h a≤L)
    (hp : w*G (Function.update u i a)≤A*∫⁻ x,G (Function.update u i x) ∂μ) :
    w*(G (Function.update u i a)*∏ j,h (Function.update u i a j)) ≤
      (L*A)*∫⁻ x,G (Function.update u i x)*∏ j,h (Function.update u i x j) ∂μ := by
  let W := ∏ j∈Finset.univ.erase i,h (u j)
  have he (x : X) : (∏ j,h (Function.update u i x j))=h x*W := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    have he' : (∏ j∈Finset.univ.erase i,h (Function.update u i x j))=W := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he',mul_comm]
  have hGu : Measurable (fun x=>G (Function.update u i x)) := hG.comp (measurable_update u)
  have hGw : Measurable (fun x=>G (Function.update u i x)*W) := hGu.mul_const W
  calc
    _ = (w*G (Function.update u i a))*h a*W := by rw [he];ring
    _ ≤ (A*∫⁻ x,G (Function.update u i x) ∂μ)*L*W :=
      mul_le_mul (mul_le_mul hp ha bot_le bot_le) le_rfl bot_le bot_le
    _ = (L*A)*∫⁻ x,G (Function.update u i x)*W ∂μ := by rw [lintegral_mul_const W hGu];ring
    _ ≤ (L*A)*∫⁻ x,G (Function.update u i x)*h x*W ∂μ := by
      apply mul_le_mul le_rfl _ bot_le bot_le
      apply lintegral_mono
      intro x
      have hm := mul_le_mul (le_refl (G (Function.update u i x))) (hh1 x) bot_le bot_le
      simpa only [mul_one] using mul_le_mul hm (le_refl W) bot_le bot_le
    _ = _ := by congr 1;apply lintegral_congr;intro x;rw [he];ring

noncomputable def polynomialWeight (p : ℕ) (s : Site) : ℝ≥0∞ := ENNReal.ofReal ((1+‖s.1‖)^p)

 theorem polynomialWeight_measurable (p : ℕ) : Measurable (polynomialWeight p) := by
  unfold polynomialWeight
  fun_prop

 theorem polynomialWeight_one_le (p : ℕ) (s : Site) : 1≤polynomialWeight p s := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact one_le_pow₀ (by linarith [norm_nonneg s.1])

 theorem polynomialWeight_bound (p : ℕ) {R : ℝ} (hR : 0≤R) (s : Site) (hs : ‖s.1‖≤R) :
    polynomialWeight p s≤ENNReal.ofReal ((1+R)^p) := by
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

noncomputable def gas (k p : ℕ) (w : Site → ℝ) (S : Finset Site) : (Fin k → Site) → ℝ≥0∞ :=
  fun u=>kernel k w S u*∏ j,polynomialWeight p (u j)

 theorem measurable_gas (k p : ℕ) (w : Site → ℝ) (S : Finset Site) : Measurable (gas k p w S) := by
  exact (measurable_kernel k w S).mul (Finset.measurable_prod _ (fun j _=>
    (polynomialWeight_measurable p).comp (measurable_pi_apply j)))

#print axioms replacement_with_product
end CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture

