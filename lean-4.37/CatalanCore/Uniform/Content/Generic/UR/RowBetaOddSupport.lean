module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSaturation
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigitPair

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric

theorem betaRowP_low {P : Parameters} {N r i : ℕ}
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) (hi : i < P.A N) :
    (CatalanMeasure.Parametric.rowP P N r).coeff i = 0 := by
  rw [betaSignedS_rowP P hg hr]
  refine coeff_mul_eq_zero_below_right _ _ (P.A N) (fun j hj => ?_) hi
  exact betaSignedS_support P hg hr (fun he => (not_le_of_gt hj) (Finset.mem_Ico.mp he).1)

theorem betaRowD_low {P : Parameters} {N r i : ℕ}
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) (hi : i < P.A N+1) :
    (CatalanMeasure.Parametric.rowD P N r).coeff i = 0 := by
  rw [betaSignedU_rowD P hg hr]
  refine coeff_mul_eq_zero_below_right _ _ (P.A N+1) (fun j hj => ?_) hi
  exact betaSignedU_support P hg hr (fun he => (not_le_of_gt hj) (Finset.mem_Ico.mp he).1)

theorem betaRowP_high {P : Parameters} {N r i : ℕ}
    (hr : r < P.n N) (hi : P.H N ≤ i) : (CatalanMeasure.Parametric.rowP P N r).coeff i = 0 :=
  (betaRowPolynomial_support P hr hi).1

theorem betaRowD_high {P : Parameters} {N r i : ℕ}
    (hr : r < P.n N) (hi : P.H N ≤ i) : (CatalanMeasure.Parametric.rowD P N r).coeff i = 0 :=
  (betaRowPolynomial_support P hr hi).2

end CatalanCore.Uniform.Content.Generic.UR
