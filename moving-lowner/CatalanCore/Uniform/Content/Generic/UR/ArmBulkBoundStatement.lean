module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmFormula
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL MeasureTheory

def armModeRankSuffix (M : TranslatedArmMode) : ℚ :=
  M.suffix / (1 - M.suffix)

def armModeRankMove (M : TranslatedArmMode) (s : ℚ) : ℚ :=
  M.moveOf s / (1 - M.suffix)

def armScale (D : TranslatedArmDesign) (k : ℕ) : ℕ :=
  D.stride * (k + 1)

def armModeSuffixAt (M : TranslatedArmMode) (n : ℕ) : ℕ :=
  ⌊armModeRankSuffix M * (n : ℚ)⌋₊

def armModeMoveAt (M : TranslatedArmMode) (n : ℕ) (s : ℚ) : ℕ :=
  ⌊armModeRankMove M s * (n : ℚ)⌋₊

def armModeTermsAt (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    List (ℚ × ℕ × ℚ) :=
  D.collectedTerms.map fun t => (t.1 + (armModeMoveAt M n t.1 : ℚ), t.2)

/-- The rational recentering from the translated value to the unshifted target. -/
def armModeOffsetAt (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) : ℚ :=
  (D.collectedTerms.map fun (s, h, c) =>
    (h : ℚ) * c * ((List.range (armModeMoveAt M n s)).map fun j =>
      ((s + (j : ℚ)) ^ (h + 1))⁻¹).sum).sum

/-- The actual alternating member at common rank n, with the declared paired deletions. -/
noncomputable def armNativeFrame (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {K : Type*} [Field K] (n : ℕ) (deleted : List ℕ) (x : K) : CauchyFrame K :=
  frameOfCell (RatData.ofTerms (armModeTermsAt D M n)) (x - (armModeOffsetAt D M n : K))
    n (armModeSuffixAt M n) deleted

noncomputable def armNativeValuation (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) : WithTop ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    GaussField.gaussVal p Unit (armNativeFrame D M n deleted (betaGaussX p)).lowner.det
  else 0

def armConductor (D : TranslatedArmDesign) : ℕ :=
  lownerArmConductor D.shifts

def armConductorPrimes (D : TranslatedArmDesign) : Finset ℕ :=
  (armConductor D).primeFactors

/-- Entry-denominator height in common-rank units, uniform in the deletion list. -/
def armModePrimeEnd (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  let span := 1 + 2 * (armModeRankSuffix M).num.natAbs
  let move := (D.shifts.map fun s => (armModeRankMove M s).num.natAbs).foldr max 0
  max span ((D.collectedTerms.map fun (s, _, c) =>
    max c.den (s.num.natAbs + s.den * (move + span))).foldr max 0)

/-- The signed score terms of the public formula before averaging the unit classes. -/
def armModeClassTerms (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    List GuardedAffineInterval :=
  let a := lownerArmClass D M u
  if D.collectedTerms.all (fun t => t.2.1 == 1)
  then a.simpleTerms else a.higherTerms

noncomputable def armModeDensity (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ZMod (armConductor D)) : ℝ → ℝ :=
  guardedAffineDensity .direct (armModeClassTerms D M u.val)

/-- The seams are endpoints of the formula's own emitted guards. -/
def armModeSeams (D : TranslatedArmDesign) (M : TranslatedArmMode) : Finset ℚ :=
  ((lownerArmUnits D.shifts).flatMap fun u =>
    (armModeClassTerms D M u).flatMap fun t => [t.lower, t.upper]).toFinset

/-- The sparse set includes the scale primes and divisors of bounded integer offsets of the
formula's seam numerators. The offset radius is fixed for a mode. -/
def armFormulaBad (D : TranslatedArmDesign) (M : TranslatedArmMode) (offset n : ℕ) :
    Finset ℕ :=
  if n = 0 then ∅ else
    n.primeFactors ∪ (armModeSeams D M).biUnion fun q =>
      (Finset.range (2 * offset + 1)).biUnion fun k =>
        (q.num * (n : ℤ) + (k : ℤ) - (offset : ℤ)).natAbs.primeFactors

/-- Uniform physical-window witnesses for each mode and every admitted paired deletion.
The public formula takes the minimum signed integral after the modewise prime limits. -/
def ArmBulkBound (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∃ (offset : ℕ) (L Berr : ℝ), 0 < L ∧ 0 ≤ Berr ∧
    ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n →
      L * (n : ℝ) < (p : ℝ) ^ 2 →
      (p : ℝ) ≤ (n : ℝ) * (armModePrimeEnd D M : ℝ) →
      p ∉ armConductorPrimes D →
      p ∉ armFormulaBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        |(w : ℝ) - (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D))
          ((p : ℝ) / (n : ℝ))| ≤ Berr * ((n : ℝ) / (p : ℝ)) ^ 2

end CatalanCore.Uniform.Content.Generic.UR
