module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Balance
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple Polynomial

noncomputable def residuePolynomial (p : Parameters) (v : Coordinates) : Polynomial ℝ :=
  C (-Primitive.R v.xi v.eta (-(p.g:ℝ))) * X*(X-1)*(X-C (p.e:ℝ)) +
  C (-2*Primitive.R v.xi v.eta 0) * (X+C (p.g:ℝ))*(X-1)*(X-C (p.e:ℝ)) +
  C (Primitive.R v.xi v.eta 1/2) * X*(X+C (p.g:ℝ))*(X-C (p.e:ℝ)) +
  C (Primitive.R v.xi v.eta (p.e:ℝ)/2) * X*(X+C (p.g:ℝ))*(X-1)

 theorem differentialNumerator_factored (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (z : ℝ) :
    differentialNumerator p v.v z = Real.sqrt v.A*(z-v.s)*(residuePolynomial p v).eval z := by
  obtain ⟨h1,h2,h3,h4⟩ := charge_numerators p v hv hRight
  have hR := radical_balance p v hv hRight
  simp only [Primitive.radicalMoment, Parameters.charges, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hR
  rw [differentialNumerator,h1,h2,h3,h4]
  simp only [residuePolynomial, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  linear_combination -Real.sqrt v.A*(z*(z+p.g)*(z-1)*(z-p.e))*hR

 theorem logarithmic_numerator_polynomial (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) :
    2*(energy p)*(numerator p v.v).derivative -
      numerator p v.v*(energy p).derivative =
      2*X*(X^2*(X+C (p.g:ℝ)))*C (Real.sqrt v.A)*(X-C v.s)*residuePolynomial p v := by
  apply Polynomial.funext
  intro z
  have h := differentialNumerator_balance p v.v z
  rw [differentialNumerator_factored p v hv hRight z] at h
  convert h.symm using 1 <;>
    simp [energy, numerator, Parameters.N, Parameters.n0, Parameters.np, Parameters.P,
      Parameters.q, Parameters.B, Polynomial.derivative_mul, Polynomial.derivative_pow] <;> ring

 theorem signed_logarithmic_numerator_polynomial (p : Parameters) (v : Coordinates)
    (hv : Shape p v) (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (ε : ℝ) :
    2*energy p*(C ε*numerator p v.v).derivative -
      (C ε*numerator p v.v)*(energy p).derivative =
      C ε*(2*X*(X^2*(X+C (p.g:ℝ)))*C (Real.sqrt v.A)*(X-C v.s)*residuePolynomial p v) := by
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]
  calc
    _ = C ε*(2*energy p*(numerator p v.v).derivative-
        numerator p v.v*(energy p).derivative) := by ring
    _ = _ := by rw [logarithmic_numerator_polynomial p v hv hRight]
#print axioms logarithmic_numerator_polynomial
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe



