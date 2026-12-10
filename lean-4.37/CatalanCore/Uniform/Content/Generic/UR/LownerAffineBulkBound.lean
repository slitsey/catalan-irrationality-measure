module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineNativePolynomial
public import CatalanCore.Uniform.Content.Generic.UR.ArmContent

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

def affineConductor (A : TranslatedArmAffineDesign) : ℕ :=
  lownerArmConductor A.shifts

def affineConductorPrimes (A : TranslatedArmAffineDesign) : Finset ℕ :=
  (affineConductor A).primeFactors

noncomputable def affineModeDensity (A : TranslatedArmAffineDesign)
    (M : TranslatedArmMode) (u : ZMod (affineConductor A)) : ℝ → ℝ :=
  guardedAffineDensity .direct ((affineModeClassTerms A M u.val).getD [])

def affineModeSeams (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) : Finset ℚ :=
  ((lownerArmUnits A.shifts).flatMap fun u =>
    ((affineModeClassTerms A M u).getD []).flatMap fun t => [t.lower, t.upper]).toFinset

def affineBad (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (offset n : ℕ) :
    Finset ℕ :=
  if n = 0 then ∅ else
    n.primeFactors ∪ (affineModeSeams A M).biUnion fun q =>
      (Finset.range (2 * offset + 1)).biUnion fun k =>
        (q.num * (n : ℤ) + (k : ℤ) - (offset : ℤ)).natAbs.primeFactors

/-- The named coefficientwise bulk witness at the formal parameter. Its fixed
prime set preserves the symbolic ranks and levels. A rational specialization
adds the primes dividing its own denominator to that set. -/
def ArmAffineBulkBound (A : TranslatedArmAffineDesign) : Prop :=
  ∀ M ∈ A.modes, ∃ (fixedBad : Finset ℕ) (offset : ℕ) (L Berr : ℝ),
    (∀ p ∈ fixedBad, p.Prime) ∧ 0 < L ∧ 0 ≤ Berr ∧
    ∀ (k p : ℕ) [Fact p.Prime],
      let n := A.stride * (k + 1)
      0 < n → L * (n : ℝ) < (p : ℝ) ^ 2 →
      p ∉ fixedBad → p ∉ affineConductorPrimes A →
      p ∉ affineBad A M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ A.depth → (∀ t ∈ deleted, t < n) →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armAffineNativeValuation A M n deleted p ∧
        |(w : ℝ) - (n : ℝ) * affineModeDensity A M (p : ZMod (affineConductor A))
          ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p) ^ 2

end CatalanCore.Uniform.Content.Generic.UR
