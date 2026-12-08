module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Product
public import CatalanCore.Uniform.Decay.Machine.Lowner.InteractionPolynomial

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open MeasureTheory Function
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open scoped ENNReal BigOperators Classical

/-- With all other particles fixed, a unit gas is a nonnegative constant times
a squared polynomial norm and the one-particle field. Atomic positions and
weights are unrestricted apart from nonnegative weights. -/
theorem unitGasTerm_coordinate_polynomial {X : Type} (point : X → ℂ) (V : ℂ → ℝ)
    (n k : ℕ) (w : X → ℝ) (hw : ∀ x,0≤w x) (S : Finset X) (u : Fin k → X) (i : Fin k) :
    ∃ P : Polynomial ℂ,∃ C : ℝ,0≤C ∧ P.natDegree≤k+S.card ∧ ∀ x : X,
      unitGasTerm point (fun x=>Real.exp (-(n:ℝ)*V (point x))) w S (Function.update u i x)=
        C*polynomialField V n P (point x) := by
  classical
  let J := {a : Fin k⊕S // a≠Sum.inl i}
  let q : J → ℂ := fun a=>point (Sum.elim u Subtype.val a.val)
  let P := interactionPolynomial q
  let C : ℝ := (∏ a ∈ S,w a)*(∏ j ∈ Finset.univ.erase i,Real.exp (-(n:ℝ)*V (point (u j))))*
    interaction (fun (_:Unit) (_:J)=>(1:ℝ)) (fun _=>q)
  have hC : 0≤C := mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun a _=>hw a))
    (Finset.prod_nonneg (fun j _=>(Real.exp_pos _).le))) (interaction_nonneg _ _)
  have hdeg : P.natDegree≤k+S.card := by
    apply (interactionPolynomial_degree q).trans
    have hh := Fintype.card_subtype_le (fun a:Fin k⊕S=>a≠Sum.inl i)
    simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using hh
  refine ⟨P,C,hC,hdeg,?_⟩
  intro x
  let z : Fin k⊕S → ℂ := point ∘ Sum.elim (Function.update u i x) Subtype.val
  have hval : z ∘ Equiv.optionSubtypeNe (Sum.inl i)=(fun a:Option J=>a.elim (point x) q) := by
    funext a
    rcases a with _|a
    · simp only [z,Function.comp_apply,Equiv.optionSubtypeNe_none,Option.elim_none,Sum.elim_inl,Function.update_self]
    · simp only [Function.comp_apply,Equiv.optionSubtypeNe_some,Option.elim_some,z]
      rcases ha : a.val with j|b
      · have hji : j≠i := fun he=>a.property (by rw [ha,he])
        simp only [q,ha,Sum.elim_inl,Function.update_of_ne hji]
      · simp only [q,ha,Sum.elim_inr]
  have hint : interaction (fun (_:Unit) (_:Fin k⊕S)=>(1:ℝ)) (fun _=>z)=
      ‖P.eval (point x)‖^2*interaction (fun (_:Unit) (_:J)=>(1:ℝ)) (fun _=>q) := by
    rw [← unit_interaction_equiv (Equiv.optionSubtypeNe (Sum.inl i)) z,hval,unit_interaction_option_polynomial]
  have hprod : (∏ j,Real.exp (-(n:ℝ)*V (point (Function.update u i x j))))=
      (∏ j ∈ Finset.univ.erase i,Real.exp (-(n:ℝ)*V (point (u j))))*Real.exp (-(n:ℝ)*V (point x)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∏ a ∈ S,w a)*(∏ j,Real.exp (-(n:ℝ)*V (point (Function.update u i x j))))*
    interaction (fun (_:Unit) (_:Fin k⊕S)=>(1:ℝ)) (fun _=>z)=_
  rw [hint,hprod]
  dsimp only [C,polynomialField]
  ring

#print axioms unitGasTerm_coordinate_polynomial
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor

