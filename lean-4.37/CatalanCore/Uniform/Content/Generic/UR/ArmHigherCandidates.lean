module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL
open scoped Matrix

/-- Greatest active pole order after collecting equal shift and order keys. -/
def armHigherOrder (D : TranslatedArmDesign) : ℕ :=
  D.collectedTerms.foldl (fun H t => max H t.2.1) 0

/-- Source support of the structured rows. The highest order is attained at
the unit shift, and only the simple half arm may occur off it at order two. -/
def armHigherStructuredSupport (D : TranslatedArmDesign) : Prop :=
  let H := armHigherOrder D
  (H = 2 ∨ H = 3) ∧
    (∃ t ∈ D.collectedTerms, t.1 = 1 ∧ t.2.1 = H) ∧
    ∀ t ∈ D.collectedTerms, t.1 = 1 ∨ (H = 2 ∧ t.1 = 1 / 2 ∧ t.2.1 = 1)

/-- The declared positive suffix and nonnegative, shift-indexed displacements. -/
def armHigherModeGuard (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  M.Covers D.shifts

/-- Oddness and the cleared physical extent at common rank n.
Fixed unit primes are handled by the finite exceptional set. -/
def armHigherPrimeGuard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) : Prop :=
  p % 2 = 1 ∧ armModePrimeEnd D M * n < p ^ 2

/-- Last pole on the physical prime window, using the fixed conductor class. -/
def armHigherSupportEnd (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : ℚ :=
  (lownerArmClass D M u).upperEnd

/-- Counted lower cutoff in common-rank coordinates. -/
def armHigherCountedLow (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℚ :=
  D.shifts.foldl
    (fun lo a => max lo ((a.den : ℚ) * armModeRankMove M a)) (armModeRankSuffix M)

section Scalar
variable {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [FloorRing A]

/-- E applies below the counted cutoff on the positive physical prime window. -/
def armHigherEntryGuard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : A) : Prop :=
  (armHigherOrder D = 2 ∨ armHigherOrder D = 3) ∧
    armHigherModeGuard D M ∧ 0 < x ∧ x < (armHigherCountedLow D M : A) ∧
    x ≤ (armHigherSupportEnd D M u : A)

/-- P uses the structured support and the positive physical prime window. -/
def armHigherPolarGuard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : A) : Prop :=
  armHigherStructuredSupport D ∧ armHigherModeGuard D M ∧
    0 < x ∧ x ≤ (armHigherSupportEnd D M u : A)

/-- I uses the source threshold in addition to the polar row's setup. -/
def armHigherImbalanceGuard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : A) : Prop :=
  armHigherPolarGuard D M u x ∧ ((armModeRankSuffix M : A) / 64) < x

/-- F uses unit-only or undisplaced half cells on the written order-two range. -/
def armHigherFoldGuard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : A) : Prop :=
  armHigherPolarGuard D M u x ∧ armHigherOrder D = 2 ∧
    ((armModeRankSuffix M : A) / 9) < x ∧ x < 2 * (armModeRankSuffix M : A) ∧
    ((1 / 2 : ℚ) ∉ D.shifts ∨ armModeRankMove M (1 / 2) = armModeRankMove M 1)

/-- E: signed constant entry charge in common-rank units. -/
def armHigherEntry (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (_u : ℕ) (_x : A) : A :=
  -((armHigherOrder D : A) + 1) * (1 + (armModeRankSuffix M : A))

/-- P: minus the two physical lengths after the unit pole, with the extra
half-arm length between the cuts when the half arm is active. -/
def armHigherPolar (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (_u : ℕ) (x : A) : A :=
  let s : A := armModeRankSuffix M
  let lengthAfter (y : A) := max 0 (1 - max 0 y) + max 0 (1 + 2 * s - max 0 y)
  let unit := lengthAfter (x - (armModeRankMove M 1 : A))
  let half := lengthAfter (x / 2 - (armModeRankMove M (1 / 2) : A))
  let middle := if D.shifts.contains (1 / 2) then max 0 (half - unit) else 0
  Neg.neg (((armHigherOrder D : A) + 1) * unit + middle)

/-- I: the signed entry row plus the distance to the nearest prime period. -/
def armHigherImbalance (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : A) : A :=
  let s : A := armModeRankSuffix M
  let k := ⌊s / x + 1 / 2⌋
  armHigherEntry D M u x + |s - x * (k : A)|

/-- F: intersect the folded interval with the two half cells in each
of the two periods. The minimum is over the paper's fixed scalar lines. -/
def armHigherFold (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (_u : ℕ) (x : A) : A :=
  let s : A := armModeRankSuffix M
  let g : A := armModeRankMove M 1
  let c := 1 + g
  let k := ⌊2 * s / x⌋
  let small := 2 * s - (k : A) * x
  let lo := if k % 2 = 0 then c else c + small
  let hi := if k % 2 = 0 then c + small else c + x
  let periodStart := ((⌊c / x⌋ : ℤ) : A) * x
  let mass (l r : A) := max 0 (min hi r - max lo l)
  let m₀ := mass periodStart (periodStart + x / 2)
  let m₁ := mass (periodStart + x / 2) (periodStart + x)
  let m₂ := mass (periodStart + x) (periodStart + 3 * x / 2)
  let m₃ := mass (periodStart + 3 * x / 2) (periodStart + 2 * x)
  let first := 2 * (m₀ + m₁)
  let last := 2 * (m₂ + m₃)
  let folded :=
    if D.shifts.contains (1 / 2) then
      min (first + min m₂ m₃)
        (min (last + min m₀ m₁) (m₀ + m₁ + m₂ + m₃))
    else min first last
  Neg.neg (3 * (1 + s + g) - (3 / 2) * (hi - lo) + folded)

end Scalar

/-- Maximum of the counted density and the admitted scalar rows. -/
noncomputable def armHigherDensity (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ZMod (armConductor D)) (x : ℝ) : ℝ := by
  classical
  let base := armModeDensity D M u x
  let u₀ := u.val
  let entry := if armHigherEntryGuard D M u₀ x then armHigherEntry D M u₀ x else base
  let polar := if armHigherPolarGuard D M u₀ x then armHigherPolar D M u₀ x else base
  let imbalance := if armHigherImbalanceGuard D M u₀ x then armHigherImbalance D M u₀ x else base
  let fold := if armHigherFoldGuard D M u₀ x then armHigherFold D M u₀ x else base
  exact max base (max entry (max polar (max imbalance fold)))

#print axioms armHigherDensity

inductive ArmHigherPivotKind where
  | principal
  | degreeOne
  | alternating
  | folded
  deriving DecidableEq

/-- Principal and alternating period counts begin at period zero. -/
structure ArmHigherPivotShape where
  kind : ArmHigherPivotKind
  principalPeriods : ℕ
  alternatingPeriods : ℕ
  probeDegree : ℕ
  deriving DecidableEq

/-- The regular whole-period pivots and the displaced half-cell fold.
The endpoints and admission windows are in common-rank units. -/
def armHigherPivots (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : List ArmHigherPivotShape := by
  letI : Decidable (armHigherStructuredSupport D) := by
    unfold armHigherStructuredSupport
    infer_instance
  letI : Decidable (armHigherModeGuard D M) :=
    inferInstanceAs (Decidable (M.Covers D.shifts))
  exact if armHigherStructuredSupport D ∧ armHigherModeGuard D M ∧
      0 < x ∧ x ≤ armHigherSupportEnd D M u then
    let H := armHigherOrder D
    let s := armModeRankSuffix M
    let g := armModeRankMove M 1
    let principal := ⌊(g + 1) / x⌋₊ + 1
    let stop := ⌊(g + 1 + 2 * s) / x⌋₊ + 1
    let regular :=
      if max (armHigherCountedLow D M) (max (2 * s) (1 / 12)) < x then
        [⟨.principal, principal, 0, 0⟩] ++
          (if H = 2 then
            [⟨.degreeOne, 2, 0, 1⟩] ++
              (if principal < stop then
                [⟨.alternating, principal, 2 * ((stop - principal + 1) / 2), 0⟩]
              else [])
           else [])
      else []
    let folded :=
      if H = 2 ∧ (1 / 2 : ℚ) ∈ D.shifts ∧
          armModeRankMove M (1 / 2) ≠ g ∧ s / 9 < x ∧ x < 2 * s then
        [⟨.folded, principal, 2 * (⌊(2 * s) / x⌋₊ / 2), 0⟩]
      else []
    regular ++ folded
  else []

/-- A nonempty open interval in the residue coordinate. -/
structure ArmHigherResidueCell where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def armHigherInsertCut (a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | b :: bs =>
    if a < b then a :: b :: bs
    else if a = b then b :: bs
    else b :: armHigherInsertCut a bs

def armHigherConsecutiveCells : List ℚ → List ArmHigherResidueCell
  | a :: b :: rest => ⟨a, b⟩ :: armHigherConsecutiveCells (b :: rest)
  | _ => []

def armHigherResidue (x a : ℚ) : ℚ :=
  a - (⌊a / x⌋ : ℚ) * x

/-- The residues of the physical endpoint cuts and the possible shifted half
pole. Zero and the period endpoint are added when constructing the cells. -/
def armHigherResidueCuts (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) : List ℚ :=
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let ends := [g, g + 1, g + 1 + 2 * s]
  let half :=
    if D.shifts.contains (1 / 2) then [x / 2 + g - armModeRankMove M (1 / 2)]
    else []
  (ends ++ half).map (armHigherResidue x)

theorem armHigherResidueCuts_length (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) : (armHigherResidueCuts D M x).length ≤ 4 := by
  unfold armHigherResidueCuts
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil]
  split <;> simp

/-- Exact endpoint residues for the physical interval and the shifted half
pole, split at consecutive distinct values. -/
def armHigherResidueCells (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (_u : ℕ) (x : ℚ) : List ArmHigherResidueCell :=
  if x ≤ 0 then [] else
    armHigherConsecutiveCells ((armHigherResidueCuts D M x).foldr armHigherInsertCut [0, x])



def armHigherRowParity (period : ℕ) (parity : Bool) : Bool :=
  (period + (if parity then 1 else 0)) % 2 == 0

/-- The pivot's row and column period lists in one parity orientation. -/
def armHigherPivotPeriods (Q : ArmHigherPivotShape) (parity : Bool) :
    List ℕ × List ℕ :=
  let main := List.range Q.principalPeriods
  let tail := (List.range Q.alternatingPeriods).map (Q.principalPeriods + ·)
  (main ++ tail.filter (fun j => armHigherRowParity j parity),
    main ++ tail.filter (fun j => !(armHigherRowParity j parity)))

def armHigherCellMid (I : ArmHigherResidueCell) : ℚ :=
  (I.lo + I.hi) / 2

/-- The leading and first digits of the translated polar prefix, with the
derivative taken before normalizing. A negative endpoint uses a signed sum. -/
def armHigherPrefixDigit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x residue : ℚ) (period : ℕ) (first derivative : Bool) : ℚ :=
  let order := armHigherOrder D - (if first then 1 else 0)
  let w := (period : ℚ) * x + residue
  let g := armModeRankMove M 1
  ((D.collectedTerms.filter fun t => t.2.1 == order).map fun t =>
    let phase := (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den
    let count := ⌊(w - g + armModeRankMove M t.1) / x + 1 - phase⌋
    let c := if derivative then -(order : ℚ) * t.2.2 else t.2.2
    let degree := order + (if derivative then 1 else 0)
    let start := min 0 count
    let sign : ℚ := if count < 0 then -1 else 1
    sign * ((List.range count.natAbs).map fun j =>
      c / (phase + ((start + (j : ℤ)) : ℚ)) ^ degree).sum).sum

noncomputable def armHigherPivotEntry (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (first : Bool) (i j : ℕ) : Polynomial ℚ :=
  let digit := armHigherPrefixDigit D M u x (armHigherCellMid I)
  if i = j then
    Polynomial.C (digit i first true) +
      if Q.probeDegree = (if first then 1 else 0) then Polynomial.X else 0
  else Polynomial.C ((digit j first false - digit i first false) / ((j : ℚ) - i))

/-- Leading and first same-residue matrices in the orientation at this cell.
Column entries are indexed in the order of the corresponding period list. -/
structure ArmHigherLocalPivot where
  rows : List ℕ
  cols : List ℕ
  leading : Matrix (Fin rows.length) (Fin rows.length) (Polynomial ℚ)
  first : Matrix (Fin rows.length) (Fin rows.length) (Polynomial ℚ)

noncomputable def armHigherLocalPivot (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (parity : Bool) : ArmHigherLocalPivot :=
  let (rows, cols) := armHigherPivotPeriods Q parity
  let entry (first : Bool) (i j : Fin rows.length) :=
    armHigherPivotEntry D M u x Q I first (rows.get i) (cols.getD j.val 0)
  ⟨rows, cols, Matrix.of (entry false), Matrix.of (entry true)⟩

/-- Exact leading determinant over the rational polynomial ring. -/
noncomputable def armHigherPivotDet (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (parity : Bool) : Polynomial ℚ :=
  (armHigherLocalPivot D M u x Q I parity).leading.det

/-- Every occurring orientation is square with nonzero leading determinant. -/
def armHigherPivotAdmitted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) : Prop :=
  ∀ I ∈ armHigherResidueCells D M u x, ∀ parity : Bool,
    let B := armHigherLocalPivot D M u x Q I parity
    B.cols.length = B.rows.length ∧ armHigherPivotDet D M u x Q I parity ≠ 0

/-- Roots at which two fixed affine cuts coincide modulo the varying period.
Between the two positive endpoints the quotient of their difference by x is monotone. -/
def armHigherCutCrossings (lo hi : ℚ) (a b : ℚ × ℚ) : List ℚ :=
  let intercept := a.1 - b.1
  let slope := a.2 - b.2
  if intercept = 0 then [] else
    let atLo := intercept / lo + slope
    let atHi := intercept / hi + slope
    let first := ⌈min atLo atHi⌉
    let last := ⌊max atLo atHi⌋
    ((List.range (last - first + 1).toNat).filterMap fun i =>
      let k := first + (i : ℤ)
      if (k : ℚ) = slope then none else
        let x := intercept / ((k : ℚ) - slope)
        if lo ≤ x ∧ x ≤ hi then some x else none)

/-- Exact endpoints for the variation of period counts, residue-cut order
and the quotient defining each prefix digit. -/
def armHigherPivotSeams (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : List ℚ :=
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let lo := s / 9
  let hi := armHigherSupportEnd D M u
  if lo ≤ 0 ∨ hi < lo then [] else
    let lines := [(0, 0), (g, 0), (g + 1, 0), (g + 1 + 2 * s, 0), (2 * s, 0)] ++
      (D.shifts.map fun a =>
        (g - armModeRankMove M a, (lownerLambdaPoleIndex a u : ℚ) / a.den))
    let guards := [armHigherCountedLow D M, 2 * s, 1 / 12]
    let crossings := lines.flatMap fun a =>
      lines.flatMap fun b => armHigherCutCrossings lo hi a b
    (crossings ++ guards.filter (fun x => decide (lo ≤ x ∧ x ≤ hi))).foldr
      armHigherInsertCut (if lo = hi then [lo] else [lo, hi])

/-- Exact old insertion-fold form, for proof-only rewriting by existing seam consumers. -/
theorem armHigherPivotSeams_eq_foldr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : armHigherPivotSeams D M u =
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let lo := s / 9
  let hi := armHigherSupportEnd D M u
  if lo ≤ 0 ∨ hi < lo then [] else
    let lines := [(0, 0), (g, 0), (g + 1, 0), (g + 1 + 2 * s, 0), (2 * s, 0)] ++
      (D.shifts.map fun a =>
        (g - armModeRankMove M a, (lownerLambdaPoleIndex a u : ℚ) / a.den))
    let guards := [armHigherCountedLow D M, 2 * s, 1 / 12]
    let crossings := lines.flatMap fun a =>
      lines.flatMap fun b => armHigherCutCrossings lo hi a b
    (crossings ++ guards.filter (fun x => decide (lo ≤ x ∧ x ≤ hi))).foldr
      armHigherInsertCut (if lo = hi then [lo] else [lo, hi]) := by
  rfl

/-- A representative for each open chamber and its finite boundary points. -/
def armHigherPivotSamples (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : List ℚ :=
  let cuts := armHigherPivotSeams D M u
  cuts ++ (armHigherConsecutiveCells cuts).map armHigherCellMid

noncomputable def armHigherPolynomialRationals (f : Polynomial ℚ) : List ℚ :=
  f.support.toList.map f.coeff

noncomputable def armHigherLocalRationals (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (parity : Bool) : List ℚ :=
  let B := armHigherLocalPivot D M u x Q I parity
  let periods := max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
    (Q.principalPeriods + Q.alternatingPeriods)
  let digits := (List.range periods).flatMap fun period =>
    [false, true].flatMap fun first => [false, true].map fun derivative =>
      armHigherPrefixDigit D M u x (armHigherCellMid I) period first derivative
  let entries := (List.finRange B.rows.length).flatMap fun i =>
    (List.finRange B.rows.length).flatMap fun j =>
      armHigherPolynomialRationals (B.leading i j) ++ armHigherPolynomialRationals (B.first i j)
  digits ++ entries ++ armHigherPolynomialRationals B.leading.det

/-- Fixed design data and all nonzero entries and leading-determinant
coefficients used for specialization in the structured chambers. -/
noncomputable def armHigherFixedRationals (D : TranslatedArmDesign)
    (M : TranslatedArmMode) : Finset ℚ :=
  (armModeRankSuffix M ::
    (D.collectedTerms.flatMap fun t => [t.1, t.2.2, armModeRankMove M t.1]) ++
    ((lownerArmUnits D.shifts).flatMap fun u =>
      (armHigherPivotSamples D M u).flatMap fun x =>
        (armHigherPivots D M u x).flatMap fun Q =>
          (armHigherResidueCells D M u x).flatMap fun I =>
            [false, true].flatMap (armHigherLocalRationals D M u x Q I))).toFinset

/-- Fixed specialization primes, independent of the determinant rank. -/
noncomputable def armHigherFixedPrimes (D : TranslatedArmDesign)
    (M : TranslatedArmMode) : Finset ℕ :=
  (armHigherFixedRationals D M).biUnion fun q =>
    q.num.natAbs.primeFactors ∪ q.den.primeFactors

/-- The sparse counted seam primes and the fixed specialization primes. -/
noncomputable def armHigherBad (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (offset n : ℕ) : Finset ℕ :=
  armFormulaBad D M offset n ∪ armHigherFixedPrimes D M

theorem armFormulaBad_subset_higher (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (offset n : ℕ) : armFormulaBad D M offset n ⊆ armHigherBad D M offset n := by
  intro p hp
  exact Finset.mem_union_left _ hp

theorem armHigherFixedPrimes_finite (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    (↑(armHigherFixedPrimes D M) : Set ℕ).Finite :=
  (armHigherFixedPrimes D M).finite_toSet

theorem armHigherBad_finite (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (offset n : ℕ) : (↑(armHigherBad D M offset n) : Set ℕ).Finite :=
  (armHigherBad D M offset n).finite_toSet

/-- Every fixed rational has integral reduction; when nonzero it reduces to
a unit. The statement uses divisibility so both facts apply to Gauss probes. -/
theorem armHigherBad_units {D : TranslatedArmDesign} {M : TranslatedArmMode}
    {offset n p : ℕ} (hgood : p ∉ armHigherBad D M offset n) (hp : p.Prime)
    {q : ℚ} (hq : q ∈ armHigherFixedRationals D M) :
    (¬ p ∣ q.den) ∧ (q.num ≠ 0 → ¬ p ∣ q.num.natAbs) := by
  have excluded (h : p ∈ q.num.natAbs.primeFactors ∪ q.den.primeFactors) : False :=
    hgood (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, h⟩))
  exact ⟨fun hd => excluded (Finset.mem_union_right _ (hp.mem_primeFactors hd q.den_nz)),
    fun hn hd => excluded (Finset.mem_union_left _ (
      hp.mem_primeFactors hd (Int.natAbs_ne_zero.mpr hn)))⟩

theorem armHigherBad_term_units {D : TranslatedArmDesign} {M : TranslatedArmMode}
    {offset n p : ℕ} (hgood : p ∉ armHigherBad D M offset n) (hp : p.Prime)
    {t : ℚ × ℕ × ℚ} (ht : t ∈ D.collectedTerms) :
    (¬ p ∣ t.1.den) ∧ (¬ p ∣ t.2.2.den) ∧ (t.2.2.num ≠ 0 → ¬ p ∣ t.2.2.num.natAbs) := by
  have hmem {q : ℚ} (h : q ∈ [t.1, t.2.2, armModeRankMove M t.1]) :
      q ∈ armHigherFixedRationals D M := by
    apply List.mem_toFinset.mpr
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, h⟩))
  exact ⟨(armHigherBad_units hgood hp (hmem (by simp))).1,
    armHigherBad_units hgood hp (hmem (by simp))⟩

#print axioms armHigherBad
#print axioms armHigherBad_term_units


end CatalanCore.Uniform.Content.Generic.UR
