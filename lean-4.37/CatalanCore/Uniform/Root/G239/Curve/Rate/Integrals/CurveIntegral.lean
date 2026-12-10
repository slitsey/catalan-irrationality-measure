module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FloorSum
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfWeights

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Polynomial.Chebyshev MeasureTheory

noncomputable def listCurve (den pole : ℕ) : ℕ → List ℤ → ℝ → ℝ
  | _,[],_ => 0
  | index,a::as,s =>
    (a:ℝ)/(den:ℝ)*(T ℝ ((((index:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)+
      listCurve den pole (index+1) as s

 theorem listCurve_continuous (den pole index : ℕ) (cs : List ℤ) :
    Continuous (listCurve den pole index cs) := by
  induction cs generalizing index with
  | nil => exact continuous_const
  | cons a cs ih =>
    change Continuous (fun s => (a:ℝ)/(den:ℝ)*
      (T ℝ ((((index:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)+
      listCurve den pole (index+1) cs s)
    exact (continuous_const.mul ((T ℝ _).continuous.comp (by fun_prop))).add (ih _)

 theorem integral_listCurve (den pole index : ℕ) (cs : List ℤ) :
    (∫ s in (0:ℝ)..(1/2:ℝ), listCurve den pole index cs s)=
      exactCoefficientsIntegral den pole index cs := by
  induction cs generalizing index with
  | nil => simp [listCurve,exactCoefficientsIntegral]
  | cons a cs ih =>
    have hhead : IntervalIntegrable
        (fun s : ℝ => (a:ℝ)/(den:ℝ)*
          (T ℝ ((((index:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)) volume 0 (1/2) :=
      (continuous_const.mul ((T ℝ _).continuous.comp (by fun_prop))).intervalIntegrable _ _
    have htail : IntervalIntegrable (listCurve den pole (index+1) cs) volume (0:ℝ) (1/2) :=
      (listCurve_continuous den pole (index+1) cs).intervalIntegrable (0:ℝ) (1/2)
    change (∫ s in (0:ℝ)..(1/2:ℝ),
      (a:ℝ)/(den:ℝ)*(T ℝ ((((index:ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1)+
        listCurve den pole (index+1) cs s)=_
    rw [intervalIntegral.integral_add hhead htail,intervalIntegral.integral_const_mul,
      halfWeight_integral,ih (index+1)]
    simp only [exactCoefficientsIntegral]
    ring

 theorem listCurve_ofFn (den pole index N : ℕ) (f : Fin N → ℤ) (s : ℝ) :
    listCurve den pole index (List.ofFn f) s=
      ∑ i:Fin N, (f i:ℝ)/(den:ℝ)*
        (T ℝ (((((index+i.val:ℕ):ℤ)-(pole:ℤ)).natAbs:ℕ):ℤ)).eval (2*s-1) := by
  induction N generalizing index with
  | zero => simp [listCurve]
  | succ N ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    simp only [listCurve,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    rw [ih (index+1)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 3
    omega

#print axioms integral_listCurve
#print axioms listCurve_ofFn
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

