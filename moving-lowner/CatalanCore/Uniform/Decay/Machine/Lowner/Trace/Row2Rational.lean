module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Balance
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2 Polynomial

noncomputable def residuePolynomial (v : Numbers.Values) : Polynomial ℝ :=
  C (-Primitive.R v.xi v.eta (-(Numbers.g:ℝ))) * X*(X-1)*(X-C (Numbers.e:ℝ)) +
  C (-2*Primitive.R v.xi v.eta 0) * (X+C (Numbers.g:ℝ))*(X-1)*(X-C (Numbers.e:ℝ)) +
  C (Primitive.R v.xi v.eta 1/2) * X*(X+C (Numbers.g:ℝ))*(X-C (Numbers.e:ℝ)) +
  C (Primitive.R v.xi v.eta (Numbers.e:ℝ)/2) * X*(X+C (Numbers.g:ℝ))*(X-1)

 theorem differentialNumerator_factored (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) (z : ℝ) :
    differentialNumerator v.v z = Real.sqrt v.A*(z-v.s)*(residuePolynomial v).eval z := by
  obtain ⟨h1,h2,h3,h4⟩ := charge_numerators v hn hb
  have hR := radical_balance v hn hb
  simp only [Primitive.radicalMoment, charges, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hR
  rw [differentialNumerator_residues,h1,h2,h3,h4]
  simp only [residuePolynomial, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  linear_combination -Real.sqrt v.A*(z*(z+Numbers.g)*(z-1)*(z-Numbers.e))*hR

 theorem logarithmic_numerator_polynomial (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) :
    2*Numbers.energy*(Numbers.numerator v.v).derivative -
      Numbers.numerator v.v*Numbers.energy.derivative =
      2*X*(X^2*(X+C (Numbers.g:ℝ)))*C (Real.sqrt v.A)*(X-C v.s)*residuePolynomial v := by
  apply Polynomial.funext
  intro z
  have h := differentialNumerator_balance v.v z
  rw [differentialNumerator_factored v hn hb z] at h
  convert h.symm using 1 <;>
    simp [Numbers.energy, Numbers.numerator, Numbers.n, Numbers.np, Numbers.E, Numbers.p,
      Numbers.q, Numbers.B, Polynomial.derivative_mul, Polynomial.derivative_pow] <;> ring

#print axioms logarithmic_numerator_polynomial
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
