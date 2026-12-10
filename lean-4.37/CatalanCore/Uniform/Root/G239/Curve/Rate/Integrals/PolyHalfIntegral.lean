module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PolyHalfDecode
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CurveIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Symmetric

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem polynomial_realCurve_eq (den pole : ℕ) (P : Polynomial GaussianInt) (s : ℝ) :
    listCurve den pole 0 (realCoefficientList pole P) s=
      (Packed.polynomialCurve P (2*pole+1) 0 pole 0 1 s).re/(den:ℝ) := by
  rw [realCoefficientList,listCurve_ofFn]
  simp only [Nat.zero_add,Packed.polynomialCurve,Rat.cast_zero,Rat.cast_one]
  change (∑ i:Fin (2*pole+1), ((P.coeff i.val).re:ℝ)/(den:ℝ)*
    (Polynomial.Chebyshev.T ℝ ((((i.val:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1))=
    Complex.reCLM (∑ i:Fin (2*pole+1),
      (GaussianInt.toComplex (P.coeff i.val)/(2^(0:ℕ):ℂ))*
        (chebyshevOn (0:ℝ) (1:ℝ) (((i.val:ℤ)-(pole:ℤ)).natAbs) s:ℂ))/(den:ℝ)
  rw [map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.reCLM_apply,pow_zero,div_one,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,chebyshevOn,
    GaussianInt.intCast_re]
  ring

 theorem packed_integral_bounds {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    (halfLower bases width scale p:ℝ)/(scale:ℝ) ≤
      (∫ s in (0:ℝ)..(1/2:ℝ),
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ)) ∧
    (∫ s in (0:ℝ)..(1/2:ℝ),
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ)) ≤
      (halfUpper bases width scale p:ℝ)/(scale:ℝ) := by
  have h := packed_coefficients_bounds hp hcheck hs hd
  have hi := integral_listCurve (p.denominator.value bases) p.pole 0 (realCoefficientList p.pole P)
  simp_rw [polynomial_realCurve_eq] at hi
  rw [← hi] at h
  exact h

#print axioms packed_integral_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


