module

public import CatalanMeasure.Parametric.Contact

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric

noncomputable section

theorem betaRowDistance_le {P : Parameters} {N r : ℕ}
    (hg : 2 * P.g N < P.n N) (hr : r < P.n N) :
    CatalanMeasure.Parametric.rowDistance P N r ≤ P.n N - 1 - P.g N := by
  unfold CatalanMeasure.Parametric.rowDistance CatalanMeasure.Parametric.rowOffset
  omega

theorem betaRowDistance_lt_C {P : Parameters} {N r : ℕ}
    (hg : 2 * P.g N < P.n N) (hr : r < P.n N) :
    CatalanMeasure.Parametric.rowDistance P N r < P.C N := by
  have hd := betaRowDistance_le hg hr
  unfold Parameters.C Parameters.L
  omega

/-- This contact cancellation needs the degree inequality at the given
scale. Zero shift, filter and common-factor orders are allowed. -/
theorem betaParametricContact {P : Parameters} {N r j : ℕ}
    (hg : 2 * P.g N < P.n N) (hr : r < P.n N) (hj : j < P.L N) :
    (∑ i ∈ Finset.range (P.H N), ((CatalanMeasure.Parametric.rowP P N r).coeff i : ℚ) *
      centralCoeffKernel ((j : ℤ)-i-1)) = ((CatalanMeasure.Parametric.rowD P N r).coeff j : ℚ) := by
  have hjC : j < P.C N := by unfold Parameters.C; omega
  have hjH : j < P.H N := by unfold Parameters.H; omega
  rcases le_or_gt r (P.g N) with hrg | hrg
  · have hd := rowDistance_le_g hrg
    have hp : ∀ i < P.L N - 1, (CatalanMeasure.Parametric.rowP P N r).coeff i = 0 := by
      intro i hi
      unfold CatalanMeasure.Parametric.rowP
      apply coeff_mul_eq_zero_below_right _ _ (P.L N-1) _ hi
      intro l hl
      apply reversedRow_coeff_eq_zero_of_lt _ (CatalanMeasure.Parametric.rowDistance P N r) _
      · simp [Chebyshev.natDegree_T]
      · exact betaRowDistance_lt_C hg hr
      · unfold Parameters.C; omega
    have hD : (CatalanMeasure.Parametric.rowD P N r).coeff j = 0 := by
      by_cases hz : CatalanMeasure.Parametric.rowDistance P N r = 0
      · simp [rowD_eq_zero_of_distance_zero hz]
      unfold CatalanMeasure.Parametric.rowD
      apply coeff_mul_eq_zero_below_right _ _ (P.L N) _ hj
      intro i hi
      apply reversedRow_coeff_eq_zero_of_lt _ (CatalanMeasure.Parametric.rowDistance P N r-1) _
      · simp [Chebyshev.natDegree_U]
      · unfold Parameters.C; omega
      · unfold Parameters.C; omega
    rw [hD, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i < P.L N-1
    · rw [hp i hi, Int.cast_zero, zero_mul]
    · rw [centralCoeffKernel_of_neg (by omega : (j : ℤ)-i-1 < 0), mul_zero]
  · have hs : Int.sign (CatalanMeasure.Parametric.rowOffset P N r) = 1 := by
      apply Int.sign_eq_one_of_pos
      unfold CatalanMeasure.Parametric.rowOffset
      omega
    have hbase : ∀ l < P.C N, PowerSeries.coeff l
        (contactSeries (reversedRow (P.C N) (Chebyshev.T ℤ (CatalanMeasure.Parametric.rowDistance P N r : ℤ)))) =
        PowerSeries.coeff l (intPolynomialSeries
          (reversedRow (P.C N) (Chebyshev.U ℤ ((CatalanMeasure.Parametric.rowDistance P N r : ℤ)-1)))) := by
      intro l hl
      exact reversedChebyshev_contact_series (betaRowDistance_lt_C hg hr) hl
    have hm := series_coeff_mul_congr_below hbase
      (intPolynomialSeries ((1-X : ℤ[X])^(P.h N))) hjC
    rw [← contactSeries_mul, ← intPolynomialSeries_mul] at hm
    rw [contactSeries_coeff_eq_sum _ hjH, coeff_intPolynomialSeries] at hm
    simpa only [CatalanMeasure.Parametric.rowP, CatalanMeasure.Parametric.rowD, hs, Polynomial.C_1, one_mul] using hm

end

end CatalanCore.Uniform.Content.Generic.UR
