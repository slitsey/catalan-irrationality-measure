module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.OrdinaryInfinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData

theorem ordinary_degree_ten {P : Parameters} (d : AlgebraicData P) (m : ℂ)
    (hm : (d.infinityPolynomial 0).eval m=0) (j : ℕ) (hj : j<5) :
    (ordinaryPolynomial (physicalRows d) m j).natDegree ≤ 10 := by
  have hd := ordinaryPolynomial_degree _ m j hj (physicalRows_degree d)
  by_cases hj0 : j=0
  · subst j
    have hc : (ordinaryPolynomial (physicalRows d) m 0).coeff 11=0 := by
      rw [physical_ordinary_leading_zero,hm]
    exact natDegree_le_pred hd hc
  · omega

theorem ordinary_degree_nine {P : Parameters} (d : AlgebraicData P) (m : ℂ)
    (h0 : (d.infinityPolynomial 0).eval m=0)
    (hy : (d.infinityPolynomial 0).derivative.eval m=0)
    (ht : deriv (fun u => (d.infinityPolynomial u).eval m) 0=0)
    (j : ℕ) (hj : j<5) :
    (ordinaryPolynomial (physicalRows d) m j).natDegree ≤ 9 := by
  have hd := ordinaryPolynomial_degree _ m j hj (physicalRows_degree d)
  by_cases hj0 : j=0
  · subst j
    have hc11 : (ordinaryPolynomial (physicalRows d) m 0).coeff 11=0 := by
      rw [physical_ordinary_leading_zero,h0]
    have hd10 := natDegree_le_pred hd hc11
    have hc10 : (ordinaryPolynomial (physicalRows d) m 0).coeff 10=0 := by
      rw [physical_ordinary_next_zero,h0,hy,ht]
      ring
    exact natDegree_le_pred hd10 hc10
  · by_cases hj1 : j=1
    · subst j
      have hc10 : (ordinaryPolynomial (physicalRows d) m 1).coeff 10=0 := by
        rw [physical_ordinary_leading_one,hy]
      exact natDegree_le_pred hd hc10
    · omega

#print axioms ordinary_degree_nine

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
