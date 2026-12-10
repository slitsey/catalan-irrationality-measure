module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.PolynomialSections
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.InfinityPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityMatching

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Polynomial AlgebraicData CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem infinity_polynomial_factor {P : Parameters} (d : AlgebraicData P) (hn : P.n0 ≠ 0) :
    d.infinityPolynomial 0=X*(X+C (a1 P : ℂ))*(X+C (beta P : ℂ))^2 := by
  apply Polynomial.funext
  intro c
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_pow] using infinity_polynomial_at_zero d hn c

theorem infinityFamily_eq {P : Parameters} (d : AlgebraicData P) (u : ℂ) :
    quarticFamily (infinityCoefficients d) u=d.infinityPolynomial u := by
  apply Polynomial.funext
  intro r
  rw [quarticFamily_eval,infinity_slice_quartic]

theorem infinity_simple_residue_roots {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    (d.infinityPolynomial 0).eval 0=0 ∧ (d.infinityPolynomial 0).derivative.eval 0 ≠ 0 ∧
      (d.infinityPolynomial 0).eval (-(a1 P : ℂ))=0 ∧
      (d.infinityPolynomial 0).derivative.eval (-(a1 P : ℂ)) ≠ 0 := by
  have hn := Nat.ne_of_gt h.n_pos
  have hp := infinity_polynomial_factor d hn
  obtain ⟨ha,hab⟩ := infinity_residue_separation h
  have hb : 0 < beta P := lt_trans ha hab
  have haC : (a1 P : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hbC : (beta P : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  have habC : (beta P : ℂ)-(a1 P : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (ne_of_gt hab)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hp]; simp
  · have he : (d.infinityPolynomial 0).derivative.eval 0=(a1 P : ℂ)*(beta P : ℂ)^2 := by
      rw [hp]
      simp [Polynomial.derivative_mul,Polynomial.derivative_pow]
    rw [he]
    exact mul_ne_zero haC (pow_ne_zero _ hbC)
  · rw [hp]; simp
  · have he : (d.infinityPolynomial 0).derivative.eval (-(a1 P : ℂ))=
        -(a1 P : ℂ)*((beta P : ℂ)-(a1 P : ℂ))^2 := by
      rw [hp]
      simp [Polynomial.derivative_mul,Polynomial.derivative_pow,sub_eq_add_neg,add_comm]
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr haC) (pow_ne_zero _ habC)

theorem infinity_node_sections {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ f : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (f i) 0) ∧
      f 0 0= -(beta P : ℂ) ∧ f 1 0=0 ∧ f 2 0= -(a1 P : ℂ) ∧ f 3 0= -(beta P : ℂ) ∧
      deriv (f 0) 0 ≠ deriv (f 3) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, (d.infinityPolynomial t).eval (f i t)=0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Injective (fun i => f i t) := by
  have hF : quarticFamily (infinityCoefficients d)=d.infinityPolynomial := funext (infinityFamily_eq d)
  obtain ⟨h0,hs0,ha,hsa⟩ := infinity_simple_residue_roots h
  obtain ⟨ha1,hab⟩ := infinity_residue_separation h
  have hb : 0 < beta P := lt_trans ha1 hab
  have h0b : (0 : ℂ) ≠ -(beta P : ℂ) := by
    exact_mod_cast (show (0 : ℝ) ≠ -beta P by linarith)
  have habC : -(a1 P : ℂ) ≠ -(beta P : ℂ) := by
    exact_mod_cast (show -a1 P ≠ -beta P by linarith)
  have h0a : (0 : ℂ) ≠ -(a1 P : ℂ) := by
    exact_mod_cast (show (0 : ℝ) ≠ -a1 P by linarith)
  obtain ⟨f,hfa,hf0,hf1,hf2,hf3,hfd,hfr,hfi⟩ := polynomialQuartic_node_sections
    (infinityCoefficients d) (by simpa only [hF] using h.local_infinity)
    (by simpa only [hF] using h0) (by simpa only [hF] using hs0)
    (by simpa only [hF] using ha) (by simpa only [hF] using hsa) h0b habC h0a
  exact ⟨f,hfa,hf0,hf1,hf2,hf3,hfd,by simpa only [hF] using hfr,hfi⟩

#print axioms infinity_node_sections

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
