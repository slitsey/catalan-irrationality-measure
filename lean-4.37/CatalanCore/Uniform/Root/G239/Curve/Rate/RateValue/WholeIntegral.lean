module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeDecode
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PolyHalfIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
open Polynomial MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem integral_listCurve (den pole index : ℕ) (cs : List ℤ) :
    (∫ s in (0:ℝ)..1, listCurve den pole index cs s)=
      exactCoefficientsIntegral den pole index cs := by
  induction cs generalizing index with
  | nil => simp [listCurve,exactCoefficientsIntegral]
  | cons a cs ih =>
    have hhead : IntervalIntegrable
        (fun s : ℝ => (a:ℝ)/(den:ℝ)*
          (Polynomial.Chebyshev.T ℝ ((((index:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)) volume 0 1 :=
      (continuous_const.mul ((Polynomial.Chebyshev.T ℝ _).continuous.comp (by fun_prop))).intervalIntegrable _ _
    have htail : IntervalIntegrable (listCurve den pole (index+1) cs) volume (0:ℝ) 1 :=
      (listCurve_continuous den pole (index+1) cs).intervalIntegrable (0:ℝ) 1
    change (∫ s in (0:ℝ)..1,
      (a:ℝ)/(den:ℝ)*(Polynomial.Chebyshev.T ℝ ((((index:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)+
        listCurve den pole (index+1) cs s)=_
    rw [intervalIntegral.integral_add hhead htail,intervalIntegral.integral_const_mul,
      weight_integral,ih (index+1)]
    simp only [exactCoefficientsIntegral]
    ring

 theorem packed_integral_bounds {bases : Powers} {width scale : ℕ} {p : Poly}
    {P : Polynomial GaussianInt} (hp : Encodes width p P) (hcheck : p.stateCheck width=true)
    (hs : 0<scale) (hd : 0<p.denominator.value bases) :
    (lower bases width scale p:ℝ)/(scale:ℝ) ≤
      (∫ s in (0:ℝ)..1,
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ)) ∧
    (∫ s in (0:ℝ)..1,
        (Packed.polynomialCurve P (2*p.pole+1) 0 p.pole 0 1 s).re/(p.denominator.value bases:ℝ)) ≤
      (upper bases width scale p:ℝ)/(scale:ℝ) := by
  have h := packed_coefficients_bounds hp hcheck hs hd
  have hi := integral_listCurve (p.denominator.value bases) p.pole 0 (realCoefficientList p.pole P)
  simp_rw [polynomial_realCurve_eq] at hi
  rw [← hi] at h
  exact h

#print axioms packed_integral_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole

