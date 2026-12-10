module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedHalfWeights
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CurveIntegral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Polynomial.Chebyshev MeasureTheory

noncomputable def halfStart (right : Bool) : ℝ := if right then 1/2 else 0
noncomputable def halfEnd (right : Bool) : ℝ := if right then 1 else 1/2

theorem integral_weighted_listCurve (right : Bool) (den pole index : ℕ) (cs : List ℤ) :
    (∫ s in halfStart right..halfEnd right,listCurve den pole index cs s)=
      weightedExactIntegral right den pole index cs := by
  induction cs generalizing index with
  | nil => simp [listCurve,weightedExactIntegral]
  | cons a cs ih =>
    have hhead : IntervalIntegrable (fun s : ℝ => (a : ℝ)/(den : ℝ)*
        (T ℝ ((((index : ℤ)-(pole : ℤ)).natAbs : ℕ) : ℤ)).eval (2*s-1)) volume (halfStart right) (halfEnd right) :=
      (continuous_const.mul ((T ℝ _).continuous.comp (by fun_prop))).intervalIntegrable _ _
    have htail : IntervalIntegrable (listCurve den pole (index+1) cs) volume (halfStart right) (halfEnd right) :=
      (listCurve_continuous den pole (index+1) cs).intervalIntegrable _ _
    change (∫ s in halfStart right..halfEnd right,
      (a : ℝ)/(den : ℝ)*(T ℝ ((((index : ℤ)-(pole : ℤ)).natAbs : ℕ) : ℤ)).eval (2*s-1)+
        listCurve den pole (index+1) cs s)=_
    have hw := weightedHalfWeight_integral right ((index : ℤ)-(pole : ℤ)).natAbs
    change (∫ s in halfStart right..halfEnd right,
      (T ℝ (((index : ℤ)-(pole : ℤ)).natAbs : ℤ)).eval (2*s-1))=_ at hw
    rw [intervalIntegral.integral_add hhead htail,intervalIntegral.integral_const_mul,hw,ih (index+1)]
    simp only [weightedExactIntegral]
    ring

#print axioms integral_weighted_listCurve
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
