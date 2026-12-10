module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartScalarLists

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

 theorem scalar_prefixSums_identity (bases : Powers) (x : ℂ) (p : List ℂ) (a : ℂ) :
    hornerPolynomial p+C a=
      (1-X)*hornerPolynomial ((prefixSums (scalarOperations bases x) p a).take (p.length-1))+
        C (a+p.sum)*X^(p.length-1) := by
  induction p generalizing a with
  | nil => simp [prefixSums,hornerPolynomial]
  | cons b p ih =>
    cases p with
    | nil => simp [prefixSums,hornerPolynomial]; ring
    | cons c p =>
      have hh := ih (a+b)
      simp only [List.length_cons,Nat.add_sub_cancel,List.take_succ_cons,prefixSums,
        scalarOperations,List.sum_cons,hornerPolynomial] at hh ⊢
      rw [map_add] at hh ⊢
      simp only [pow_succ,add_assoc] at hh ⊢
      linear_combination X*hh

 theorem scalar_divideOneMinus (bases : Powers) (x : ℂ) (p : List ℂ) :
    hornerPolynomial p=(1-X)*hornerPolynomial (divideOneMinus (scalarOperations bases x) p)+
      C p.sum*X^(p.length-1) := by
  have h := scalar_prefixSums_identity bases x p 0
  simpa [divideOneMinus,scalar_integer] using h

 theorem scalar_divideOneMinus_of_sum_zero (bases : Powers) (x : ℂ) (p : List ℂ)
    (h : p.sum=0) :
    hornerPolynomial p=(1-X)*hornerPolynomial (divideOneMinus (scalarOperations bases x) p) := by
  simpa [h] using scalar_divideOneMinus bases x p

#print axioms scalar_divideOneMinus
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
