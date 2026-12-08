module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Integrals Lowner.Numbers.Box Lowner.CoverAux Set
open CatalanCore.Uniform.Decay.Class

/-- Analytic facts required by the residual-to-integral theorem, exported
without any coefficient, midpoint normalization or numerical lower bound. -/
structure IntegralData.Regular (I : IntegralData) : Prop where
  numerator : ContinuousOn I.numerator (Icc 0 1)
  denominator : ContinuousOn I.denominator (Icc 0 1)
  radical : ContinuousOn I.radical (Icc 0 1)
  square : ∀ t ∈ Icc (0:ℝ) 1,(I.radical t)^2=I.radicand t
  nonzero : ∀ t ∈ Icc (0:ℝ) 1,I.denominator t*I.radical t ≠ 0

theorem finite_regular {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (q : ℝ) (j : ℕ) (c : ℂ) : (finiteData a.data q j c).Regular := by
  let g := a.factors q
  have hg : g.Valid := a.factors_valid q
  change (IntegralData.mk (fun t => (g.momentNumerator 2 j c
    ((canceledCritical a.data).map (algebraMap ℝ ℂ))).eval (t:ℂ))
    (g.denominator 4) (g.radical 4) (g.radicand 4)).Regular
  constructor
  · have h : Continuous (fun t : ℝ => (g.momentNumerator 2 j c
        ((canceledCritical a.data).map (algebraMap ℝ ℂ))).eval (t:ℂ)) := by fun_prop
    exact h.continuousOn
  · have he : g.denominator 4 = fun t : ℝ => (g.denominatorPolynomial 4).eval (t:ℂ) :=
      funext (fun t => (g.denominatorPolynomial_eval 4 t).symm)
    rw [he]
    have h : Continuous (fun t : ℝ => (g.denominatorPolynomial 4).eval (t:ℂ)) := by fun_prop
    exact h.continuousOn
  · exact hg.radical_continuousOn 4 (by decide)
  · intro t _
    exact g.radical_square 4 t
  · intro t ht
    exact mul_ne_zero (hg.denominator_ne 4 (by decide) ht) (hg.radical_ne 4 (by decide) ht)

theorem infinity_regular {D : ClassDRationalDesign} (a : NumbersAlgebra D) (level : Bool) :
    (infinityData a.data level).Regular := by
  let g := InfinityFactors.fromData a.data
  have hg : g.Valid := InfinityFactors.fromData_valid a.data a.admissible
  change (IntegralData.mk (fun t => (if level then InfinityFactors.levelPolynomial a.data 2
      else InfinityFactors.phasePolynomial a.data 2).eval (t:ℂ))
    (g.denominator 2) (g.radical 2) (g.radicand 2)).Regular
  constructor
  · have h : Continuous (fun t : ℝ => (if level then InfinityFactors.levelPolynomial a.data 2
        else InfinityFactors.phasePolynomial a.data 2).eval (t:ℂ)) := by fun_prop
    exact h.continuousOn
  · have he : g.denominator 2 = fun t : ℝ => (g.denominatorPolynomial 2).eval (t:ℂ) :=
      funext (fun t => (g.denominatorPolynomial_eval 2 t).symm)
    rw [he]
    have h : Continuous (fun t : ℝ => (g.denominatorPolynomial 2).eval (t:ℂ)) := by fun_prop
    exact h.continuousOn
  · exact hg.radical_continuousOn 2 (by decide)
  · intro t _
    exact g.radical_square 2 t
  · intro t ht
    exact mul_ne_zero (hg.denominator_ne 2 (by decide) ht) (hg.radical_ne 2 (by decide) ht)

theorem leaf_regular {n : ℕ} {D : ClassDRationalDesign} (leaf : ValueLeaf n)
    (a : NumbersAlgebra D) (x : Fin n → ℝ) : (leafData leaf a.data x).Regular := by
  cases leaf with
  | reW q => exact finite_regular a (q.eval x) 1 1
  | imW q => exact finite_regular a (q.eval x) 1 1
  | V q => exact finite_regular a (q.eval x) 2 (1/2)
  | rePhaseInf => exact infinity_regular a false
  | imPhaseInf => exact infinity_regular a false
  | L => exact infinity_regular a true

#print axioms finite_regular
#print axioms infinity_regular
#print axioms leaf_regular
end CatalanCore.Uniform.Decay.Machine.Direct
