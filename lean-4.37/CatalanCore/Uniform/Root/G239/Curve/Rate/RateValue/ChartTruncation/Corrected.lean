module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedSource
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedFactors
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedInfinity
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Drop

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem correctedPolynomial_degree_seventeen {P : Parameters} (d : AlgebraicData P)
    (hnode : OrdinaryLocalNode d.infinityPolynomial (-(beta P : ℂ)) 0)
    (j : ℕ) (hj : j<5) : (correctedPolynomial d j).natDegree ≤ 17 := by
  have hd := correctedPolynomial_degree d j hj
  by_cases hj0 : j=0
  · subst j
    have hc19 : (correctedPolynomial d 0).coeff 19=0 := by
      rw [correctedPolynomial_leading_zero,hnode.1]
    have hd18 := natDegree_le_pred hd hc19
    have hc18 : (correctedPolynomial d 0).coeff 18=0 := by
      rw [correctedPolynomial_next_zero,hnode.1,hnode.2.1,hnode.2.2.1]
      ring
    exact natDegree_le_pred hd18 hc18
  · by_cases hj1 : j=1
    · subst j
      have hc18 : (correctedPolynomial d 1).coeff 18=0 := by
        rw [correctedPolynomial_leading_one,hnode.2.1]
      exact natDegree_le_pred hd hc18
    · omega

theorem corrected_quotient_degree {P : Parameters} (d : AlgebraicData P)
    (hnode : OrdinaryLocalNode d.infinityPolynomial (-(beta P : ℂ)) 0)
    (j : ℕ) (hj : j<5) (q : ℂ[X]) (hf : correctedPolynomial d j=correctedB^4*q) :
    q.natDegree ≤ 9 := by
  by_cases hq : q=0
  · simp [hq]
  · have hb : correctedB ≠ 0 := by
      unfold correctedB
      exact mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℂ))
    have hb4 : (correctedB^4).natDegree=8 := by
      unfold correctedB
      compute_degree <;> norm_num
    have hd := correctedPolynomial_degree_seventeen d hnode j hj
    rw [hf,natDegree_mul (pow_ne_zero _ hb) hq,hb4] at hd
    omega

theorem scalar_corrected_semantics {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x : ℂ)
    (hnode : OrdinaryLocalNode d.infinityPolynomial (-(beta P : ℂ)) 0)
    (j : ℕ) (hj : j<5) :
    let cs := Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
      (d.v 0) (d.v 1) (d.v 2) (d.v 3)
    let raw := rawCorrectedRow (scalarOperations bases x) (algebraicNormalized P) cs j
    hornerPolynomial raw=(X^4*(1-X)^4)*hornerPolynomial
      ((corrected (scalarOperations bases x) (algebraicNormalized P) cs).getD j []) ∧
    hornerPolynomial ((divideOneMinusPow (scalarOperations bases x) 4 (raw.drop 4)).take 10)=
      hornerPolynomial (divideOneMinusPow (scalarOperations bases x) 4 (raw.drop 4)) := by
  let cs := Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
    (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  let raw := rawCorrectedRow (scalarOperations bases x) (algebraicNormalized P) cs j
  obtain ⟨q,hq⟩ := correctedPolynomial_factor d j hj
  have hdeg := corrected_quotient_degree d hnode j hj q hq
  have hp : hornerPolynomial raw=X^4*(1-X)^4*q := by
    change hornerPolynomial (rawCorrectedRow (scalarOperations bases x) (algebraicNormalized P)
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) j)=_
    rw [scalar_rawCorrectedRow d bases ha x j hj,hq]
    unfold correctedB
    ring
  have hdrop : hornerPolynomial (raw.drop 4)=(1-X)^4*q :=
    horner_drop_of_factor 4 raw _ (by simpa only [mul_assoc] using hp)
  have hdiv := divideOneMinusPow_of_factor bases x 4 (raw.drop 4) q hdrop
  have htake := drop_divide_take_of_factor bases x 4 4 10 raw q hp (by omega)
  constructor
  · rw [corrected_getD _ _ _ _ hj,htake,hp]
  · rw [htake,hdiv]

#print axioms scalar_corrected_semantics

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
