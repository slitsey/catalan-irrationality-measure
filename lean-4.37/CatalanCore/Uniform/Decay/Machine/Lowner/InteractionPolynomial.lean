module
public import CatalanCore.Uniform.Decay.Machine.Lowner.OrdinarySlots
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open scoped BigOperators

theorem unit_interaction_option {I : Type} [Fintype I] [DecidableEq I] (q : I → ℂ) (z : ℂ) :
    interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ)) (fun _ a => a.elim z q) =
      (∏ i, ‖z - q i‖)^2 * interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => q) := by
  classical
  rw [unit_interaction_all_pairs, unit_interaction_all_pairs]
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, ↓reduceIte,
    Option.some.injEq, reduceCtorEq, one_mul]
  have hn : ∏ i, ‖q i-z‖ = ∏ i, ‖z-q i‖ := Finset.prod_congr rfl fun i _ => norm_sub_rev _ _
  simp_rw [Finset.prod_mul_distrib]
  rw [hn]
  ring

noncomputable def interactionPolynomial {I : Type} [Fintype I] (q : I → ℂ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (q i))

theorem interactionPolynomial_degree {I : Type} [Fintype I] (q : I → ℂ) :
    (interactionPolynomial q).natDegree ≤ Fintype.card I := by
  unfold interactionPolynomial
  exact (Polynomial.natDegree_prod_le _ _).trans (by simp)

theorem unit_interaction_option_polynomial {I : Type} [Fintype I] [DecidableEq I] (q : I → ℂ) (z : ℂ) :
    interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ)) (fun _ a => a.elim z q) =
      ‖(interactionPolynomial q).eval z‖^2 *
        interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => q) := by
  rw [unit_interaction_option]
  simp only [interactionPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, norm_prod]

end CatalanCore.Uniform.Decay.Machine.Lowner

