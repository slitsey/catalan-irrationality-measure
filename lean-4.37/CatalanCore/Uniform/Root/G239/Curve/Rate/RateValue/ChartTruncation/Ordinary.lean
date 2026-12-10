module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.OrdinaryDegrees

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem ordinary_getD {A : Type*} (o : Operations A) (cs : List (List A)) (m : A)
    (degree j : ℕ) (hj : j<5) :
    (ordinary o cs m degree).getD j []=(rawOrdinaryRow o cs m j).take (degree+1) := by
  unfold ordinary rawOrdinaryRow
  rw [List.getD_eq_getElem _ [] (by simpa using hj)]
  simp only [List.getElem_map,List.getElem_range]

theorem scalar_ordinary_of_degree {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x m : ℂ) (degree j : ℕ) (hj : j<5)
    (hd : (ordinaryPolynomial (physicalRows d) m j).natDegree ≤ degree) :
    hornerPolynomial ((ordinary (scalarOperations bases x)
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m degree).getD j [])=
      ordinaryPolynomial (physicalRows d) m j := by
  rw [ordinary_getD _ _ _ _ _ hj,hornerPolynomial_take_eq _ (degree+1) ?_,
    scalar_rawOrdinaryRow_source d bases ha x m j hj]
  intro i hi
  rw [scalar_rawOrdinaryRow_source d bases ha x m j hj]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem scalar_ordinary_ten {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (hn : P.n0 ≠ 0) (x m : ℂ) (hm : m= -(a1 P : ℂ) ∨ m=0)
    (j : ℕ) (hj : j<5) :
    hornerPolynomial ((ordinary (scalarOperations bases x)
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m 10).getD j [])=
      hornerPolynomial (rawOrdinaryRow (scalarOperations bases x)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m j) := by
  rw [scalar_ordinary_of_degree d bases ha x m 10 j hj ?_,scalar_rawOrdinaryRow_source d bases ha x m j hj]
  apply ordinary_degree_ten d m ?_ j hj
  rw [Fields.Sheets.Marked.infinity_polynomial_at_zero d hn]
  rcases hm with rfl|rfl <;> ring

theorem scalar_ordinary_nine {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x : ℂ)
    (hnode : OrdinaryLocalNode d.infinityPolynomial (-(beta P : ℂ)) 0)
    (j : ℕ) (hj : j<5) :
    hornerPolynomial ((ordinary (scalarOperations bases x)
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) (-(beta P : ℂ)) 9).getD j [])=
      hornerPolynomial (rawOrdinaryRow (scalarOperations bases x)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3)) (-(beta P : ℂ)) j) := by
  rw [scalar_ordinary_of_degree d bases ha x _ 9 j hj ?_,scalar_rawOrdinaryRow_source d bases ha x _ j hj]
  exact ordinary_degree_nine d _ hnode.1 hnode.2.1 hnode.2.2.1 j hj

#print axioms scalar_ordinary_ten
#print axioms scalar_ordinary_nine

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
