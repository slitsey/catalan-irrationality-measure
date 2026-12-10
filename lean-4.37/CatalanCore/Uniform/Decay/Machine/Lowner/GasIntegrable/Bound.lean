module

public import CatalanCore.Uniform.Decay.Machine.Lowner.InteractionPolynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Measure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable
open MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open scoped BigOperators Classical

 theorem unit_interaction_polynomial_bound {I : Type} [Fintype I] [DecidableEq I] (z : I → ℂ) :
    interaction (fun (_:Unit) (_:I)=>(1:ℝ)) (fun _=>z)≤
      ∏ i,(1+‖z i‖)^(2*Fintype.card I) := by
  rw [unit_interaction_all_pairs]
  calc
    _ ≤ ∏ i,∏ j,(1+‖z i‖)*(1+‖z j‖) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.prod_nonneg (fun j _=>by split_ifs <;> positivity)
      · intro i _
        apply Finset.prod_le_prod₀
        · intro j _
          split_ifs <;> positivity
        · intro j _
          split_ifs with he
          · subst j
            nlinarith [norm_nonneg (z i),sq_nonneg ‖z i‖]
          · have hh := norm_sub_le (z i) (z j)
            nlinarith [mul_nonneg (norm_nonneg (z i)) (norm_nonneg (z j))]
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Finset.prod_pow]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_add]
      congr 1
      omega

/-- Polynomial interaction growth reduces mixed-gas integrability to the
single-particle exponential-polynomial moments. Atomic weights may have either sign. -/
theorem of_moments {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (point : X → ℂ) (hpoint : Measurable point) (v : X → ℝ) (hv : Measurable v)
    (hv0 : ∀ x,0≤v x)
    (hMom : ∀ m : ℕ,Integrable (fun x=>v x*(1+‖point x‖)^m) μ)
    (k : ℕ) (w : X → ℝ) (S : Finset X) :
    Integrable (unitGasTerm (k:=k) point v w S) (Measure.pi (fun _=>μ)) := by
  let m := 2*(k+S.card)
  let B : ℝ := |∏ a ∈ S,w a| *(∏ a ∈ S,(1+‖point a‖)^m)
  have hB : 0≤B := by dsimp [B];positivity
  have hprod : Integrable (fun u : Fin k → X=>∏ j,(v (u j)*(1+‖point (u j)‖)^m))
      (Measure.pi (fun _=>μ)) := Integrable.fintype_prod (fun _=>hMom m)
  apply (hprod.const_mul B).mono'
  · exact (measurable_unitGasTerm point v w hpoint hv S).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun u=>?_)
    have hi := unit_interaction_polynomial_bound (point ∘ Sum.elim u Subtype.val : Fin k⊕S → ℂ)
    have hI0 : 0 ≤ interaction (fun (_:Unit) (_:Fin k⊕S)=>(1:ℝ))
        (fun _=>point ∘ Sum.elim u Subtype.val) := interaction_nonneg _ _
    have hvp : 0≤∏ j,v (u j) := Finset.prod_nonneg (fun j _=>hv0 _)
    have hh := mul_le_mul_of_nonneg_left hi (mul_nonneg (abs_nonneg (∏ a ∈ S,w a)) hvp)
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,Fintype.prod_sum_type,
      Function.comp_apply,Sum.elim_inl,Sum.elim_inr,Finset.prod_coe_sort] at hh
    rw [show (∏ a : S,(1+‖point (a:X)‖)^(2*(k+S.card))) = ∏ a ∈ S,(1+‖point a‖)^(2*(k+S.card)) from Finset.prod_coe_sort S (fun a : X => (1+‖point a‖)^(2*(k+S.card)))] at hh
    rw [unitGasTerm,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hvp,abs_of_nonneg hI0]
    convert hh using 1 <;> simp only [Finset.prod_mul_distrib,B,m] <;> ring

#print axioms of_moments
end CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable




