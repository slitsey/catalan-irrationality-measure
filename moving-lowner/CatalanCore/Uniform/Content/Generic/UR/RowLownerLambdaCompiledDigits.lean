module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaLeading
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p d : ℕ}

local notation "k" => IsLocalRing.ResidueField R
local notation "P" => algebraMap R K ϖ

variable (hp : p.Prime) (hpv : PAdicVal v p) (hϖ : Irreducible ϖ)
  (hP : v (algebraMap R K ϖ : K) = 1) (hcast : (algebraMap R K ϖ : K) = (p : K))
  (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
  (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
  (S : CauchyScheme)
  (hden : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den ∧ ¬ p ∣ (S.netCoeff a.1 a.2).den)

include hp hpv hϖ hP hcast hvR hden

/-- The normalized prefix of the actual pencil reduces to the leading
rational sum, with all lower orders absent. -/
theorem lownerLambda_prefix_residue (hd : 0 < d) (t : ℕ)
    (hsmall : ∀ i < t, ∀ a ∈ lownerActiveTerms S,
      ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2)
    (horder : ∀ i < t, ∀ a ∈ lownerActiveTerms S, lownerPoleAt p i a.1 → a.2 ≤ d)
    (hQ : ¬ p ∣ (lownerLambdaLeadingPrefix S p d t).den)
    (hv : 0 ≤ v (P ^ d * (RatData.ofTerms S.terms).f t)) :
    lownerResidue hR (P ^ d * (RatData.ofTerms S.terms).f t) hv =
      lownerQDigit k (lownerLambdaLeadingPrefix S p d t) := by
  have hP' : v (p : K) = 1 := (congrArg v hcast).symm.trans hP
  have h := lownerLambda_prefix_first_digit hp hpv hP' hd S hden hsmall horder
  have heq : 1 ≤ v (P ^ d * (RatData.ofTerms S.terms).f t -
      (lownerLambdaLeadingPrefix S p d t : K)) := by
    rw [hcast]
    exact h
  exact (lownerResidue_eq_of_sub hR hvR hv (lownerRatIntegral hpv _ hQ) heq).trans
    (lownerRatDigit hR hpv hϖ hP hvR _ hQ)

/-- The free diagonal and the lower pole orders do not change the first
digit in the normalized pencil. -/
theorem lownerLambda_diagonal_residue (x : K) (hx : 0 ≤ v x) (t : ℕ)
    (hsmall : ∀ i < t, ∀ a ∈ lownerActiveTerms S,
      ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2)
    (horder : ∀ i < t, ∀ a ∈ lownerActiveTerms S, lownerPoleAt p i a.1 → a.2 ≤ d)
    (hQ : ¬ p ∣ (lownerLambdaLeadingDiagonal S p d t).den)
    (hv : 0 ≤ v (P ^ (d + 1) * (x + (RatData.ofTerms S.terms).dsum t))) :
    lownerResidue hR (P ^ (d + 1) * (x + (RatData.ofTerms S.terms).dsum t)) hv =
      lownerQDigit k (lownerLambdaLeadingDiagonal S p d t) := by
  have hP' : v (p : K) = 1 := (congrArg v hcast).symm.trans hP
  have h := lownerLambda_diagonal_first_digit hp hpv hP' S x hx hden hsmall horder
  have heq : 1 ≤ v (P ^ (d + 1) * (x + (RatData.ofTerms S.terms).dsum t) -
      (lownerLambdaLeadingDiagonal S p d t : K)) := by
    rw [hcast]
    exact h
  exact (lownerResidue_eq_of_sub hR hvR hv (lownerRatIntegral hpv _ hQ) heq).trans
    (lownerRatDigit hR hpv hϖ hP hvR _ hQ)

end

end CatalanCore.Uniform.Content.Generic.UR
