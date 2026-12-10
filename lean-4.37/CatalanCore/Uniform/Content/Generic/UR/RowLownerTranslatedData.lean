module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerCompiledL2
public import CatalanCore.Uniform.Content.Generic.UR.LownerRankCopied

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied CatalanCore.Uniform.Content.Generic.HOL
open scoped BigOperators

/-- Whole periods in the shifted unit coordinate, with an optional even alternating tail.
The tail's row parity is specified in that same coordinate. -/
structure TranslatedLownerPivot where
  firstPeriod : ℕ
  principalPeriods : ℕ
  alternatingPeriods : ℕ
  rowParity : Bool
  probeDegree : ℕ

/-- All terms on an original pole coset must move together before aggregating them. -/
def translatedLownerSharedMoves (S : CauchyScheme) (P : CauchyRankParams)
    (r mode : ℕ) : Prop :=
  ∀ a ∈ S.terms.zipIdx, ∀ b ∈ S.terms.zipIdx, a.1.1 = b.1.1 →
    P.move r mode a.2 = P.move r mode b.2

/-- Order two or three, one active highest coset at 1, and units at this prime.
The rational geometry and displacement rays are the fields of the selected rank mode.
The integer displacement is its declared floor at the original common rank. -/
def translatedLownerHigherGuard (S : CauchyScheme) (P : CauchyRankParams)
    (k p H : ℕ) : Prop :=
  let g := P.geometryAt k
  let mode := P.mode g.mode
  (H = 2 ∨ H = 3) ∧ p % 2 = 1 ∧
    0 ≤ mode.suffixRatio ∧ mode.armMoves.length = S.terms.length ∧
    (∀ q ∈ mode.armMoves, 0 ≤ q) ∧
    translatedLownerSharedMoves S P g.commonRank g.mode ∧
    (1, H) ∈ lownerActiveTerms S ∧
    (∀ a ∈ lownerActiveTerms S, a.2 ≤ H ∧ (a.2 = H → a.1 = 1)) ∧
    (∀ a ∈ lownerActiveTerms S,
      ¬ p ∣ a.1.den ∧ ¬ p ∣ (S.netCoeff a.1 a.2).den ∧
      ¬ (p : ℤ) ∣ (S.netCoeff a.1 a.2).num) ∧
    P.heightFactor S * g.commonRank < p ^ 2

/-- Leading polar prefix sums use the original shift and the actual integer move.
Retain exactly the summands whose denominator numerator is divisible by p. -/
def translatedLownerPolarDigit (S : CauchyScheme) (P : CauchyRankParams)
    (k p order : ℕ) (derivative : Bool) (t : ℤ) : ℚ :=
  let g := P.geometryAt k
  (S.terms.zipIdx.map fun (a, i) =>
    if a.2.1 = order then
      let c := if derivative then -(order : ℚ) * a.2.2 else a.2.2
      let exponent := order + if derivative then 1 else 0
      ((List.range (t.toNat + P.move g.commonRank g.mode i)).map fun j =>
        if (p : ℤ) ∣ (a.1.den : ℤ) * (j : ℤ) + a.1.num then
          c / (((j : ℚ) + a.1) / (p : ℚ)) ^ exponent
        else 0).sum
    else 0).sum

/-- The untreated polar-assignment cost on a physical edge. -/
def translatedLownerPolarCost (S : CauchyScheme) (P : CauchyRankParams)
    (k p H : ℕ) (t u : ℤ) : ℕ :=
  if t = u then
    ((List.range (H + 1)).map fun j =>
      if translatedLownerPolarDigit S P k p j true t ≠ 0 then j + 1 else 0).foldl max 0
  else
    (((List.range (H + 1)).map fun j =>
      if translatedLownerPolarDigit S P k p j false t ≠
          translatedLownerPolarDigit S P k p j false u then j else 0).foldl max 0) +
      if t % p = u % p then 1 else 0

/-- Parameter in the w=t+G coordinate. The highest active unit term supplies G. -/
def translatedLownerUnitMove (S : CauchyScheme) (P : CauchyRankParams)
    (k H : ℕ) : ℕ :=
  let g := P.geometryAt k
  match S.terms.zipIdx.find? (fun a => a.1.1 = 1 ∧ a.1.2.1 = H ∧ a.1.2.2 ≠ 0) with
  | some a => P.move g.commonRank g.mode a.2
  | none => 0

def TranslatedLownerPivot.labels (Q : TranslatedLownerPivot) (p : ℕ)
    (isRow : Bool) : List ℕ :=
  let first := Q.firstPeriod * p
  let main := (List.range (Q.principalPeriods * p)).map (first + ·)
  let tail := (List.range (Q.alternatingPeriods * p)).map
    (first + Q.principalPeriods * p + ·)
  let parity := if isRow then Q.rowParity else !Q.rowParity
  main ++ tail.filter (fun w => (w % 2 == 0) == parity)

/-- Omitted pivot columns become unit border rows and omitted pivot rows become
unit border columns. The Bool distinguishes the unit border from physical labels. -/
def translatedLownerResidual (physical pivotSame pivotOpp physicalOpp : List ℕ) :
    List (ℕ × Bool) :=
  ((physical.filter fun w => w ∉ pivotSame).map fun w => (w, false)) ++
    ((pivotOpp.filter fun w => w ∉ physicalOpp).map fun w => (w, true))

section DVR

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} {v : AddValuation K (WithTop ℤ)} {p : ℕ}

/-- Finite signed sum from the origin, valid also at virtual nodes before the physical start. -/
def translatedLownerPrefix (a c : ℚ) (j : ℕ) (n : ℤ) : ℚ :=
  if 0 ≤ n then
    ((List.range n.toNat).map fun m => c / ((m : ℚ) + a) ^ j).sum
  else
    -((List.range n.natAbs).map fun m => c / ((m : ℚ) + (n : ℚ) + a) ^ j).sum

/-- Rationally recentered normalized pencil at the shifted Gauss probe.
Lower-order terms retain their own shifted cut and actual period index. -/
def translatedLownerAmbient (S : CauchyScheme) (P : CauchyRankParams)
    (k p H a : ℕ) (x : K) (w w' : ℕ) : K :=
  let g := P.geometryAt k
  let G := translatedLownerUnitMove S P k H
  let polarSum : Bool → ℕ → ℚ := fun derivative z =>
    (S.terms.zipIdx.map fun (b, i) =>
      let j := b.2.1
      translatedLownerPrefix b.1 (if derivative then -(j : ℚ) * b.2.2 else b.2.2)
        (j + if derivative then 1 else 0)
        ((z : ℤ) - (G : ℤ) + (P.move g.commonRank g.mode i : ℤ))).sum
  if w = w' then
    (p : K) ^ (H + 1) * (polarSum true w : K) + (p : K) ^ a * x
  else
    (p : K) ^ (H + 1) * (((polarSum false w' - polarSum false w) / ((w' : ℚ) - w) : ℚ) : K)

/-- The exact pivot block and bordered Schur complement. The eventual proof uses
the physical entries of this ambient pencil and the unit-border determinant identity. -/
def translatedLownerPivotBlock (A : ℕ → ℕ → K) (rows cols : List ℕ) :
    Matrix (Fin rows.length) (Fin rows.length) K :=
  Matrix.of fun i j => A (rows.getD i.val 0) (cols.getD j.val 0)

noncomputable def translatedLownerSchur (A : ℕ → ℕ → K) (pr pc : List ℕ)
    (rr rc : List (ℕ × Bool)) : Matrix (Fin rr.length) (Fin rr.length) K := by
  classical
  let unit : ℕ → ℕ → K := fun i j => if i = j then 1 else 0
  let row (i : Fin rr.length) := rr.getD i.val (0, false)
  let col (j : Fin rr.length) := rc.getD j.val (0, false)
  let B : Matrix (Fin pr.length) (Fin rr.length) K := Matrix.of fun i j =>
    if (col j).2 then unit (pr.getD i.val 0) (col j).1 else A (pr.getD i.val 0) (col j).1
  let C : Matrix (Fin rr.length) (Fin pr.length) K := Matrix.of fun i j =>
    if (row i).2 then unit (row i).1 (pc.getD j.val 0) else A (row i).1 (pc.getD j.val 0)
  let E : Matrix (Fin rr.length) (Fin rr.length) K := Matrix.of fun i j =>
    match (row i).2, (col j).2 with
    | false, false => A (row i).1 (col j).1
    | true, false | false, true => unit (row i).1 (col j).1
    | true, true => 0
  exact E - C * (translatedLownerPivotBlock A pr pc)⁻¹ * B

/-- Every virtual or physical numerator used by the chosen periods stays below p²
and avoids zero. All row-column node differences stay below p². -/
def translatedLownerVirtualRange (S : CauchyScheme) (P : CauchyRankParams)
    (k p H : ℕ) (labels : List ℕ) : Prop :=
  let g := P.geometryAt k
  let G := translatedLownerUnitMove S P k H
  (∀ w ∈ labels, ∀ w' ∈ labels, ((w' : ℤ) - (w : ℤ)).natAbs < p ^ 2) ∧
  ∀ w ∈ labels, ∀ a ∈ S.terms.zipIdx,
    let n : ℤ := (w : ℤ) - (G : ℤ) + (P.move g.commonRank g.mode a.2 : ℤ)
    ∀ j : ℤ, min n 0 ≤ j → j < max n 0 →
      let num := (a.1.1.den : ℤ) * j + a.1.1.num
      num ≠ 0 ∧ num.natAbs < p ^ 2

theorem translatedLownerFrame_f (D : RankCauchyScheme) (k : ℕ) (x : K) (t : ℕ) :
    (D.frame k x).f (t : ℤ) = (RatData.ofTerms (D.memberScheme k).terms).f t := by
  exact frameOfCell_f _ _ _ _ _ _

theorem translatedLownerFrame_d (D : RankCauchyScheme) (k : ℕ) (x : K) (t : ℕ) :
    (D.frame k x).d (t : ℤ) =
      x - (D.e0At (D.geometryAt k).commonRank (D.geometryAt k).mode : K) +
        (RatData.ofTerms (D.memberScheme k).terms).dsum t := by
  change (frameOfCell _ _ _ _ _).d (t : ℤ) = _
  rw [frameOfCell_d]
  simp only [mul_one, sub_zero, RatData.dsum]
  rfl

theorem translatedLownerFrame_rows_nonneg (D : RankCauchyScheme) (k : ℕ) (x : K)
    (i : Fin (D.frame k x).n) : 0 ≤ (D.frame k x).xs i :=
  lownerCellRows_nonneg _ _ _ _ _ i

theorem translatedLownerFrame_cols_nonneg (D : RankCauchyScheme) (k : ℕ) (x : K)
    (i : Fin (D.frame k x).n) : 0 ≤ (D.frame k x).ys i :=
  lownerCellCols_nonneg _ _ _ _ _ i

/-- A Gauss probe does not lose a lower valuation bound when passing from the
scaled indeterminate back to the original indeterminate. The equality-free
form also covers a zero determinant. -/
def TranslatedLownerGaussProbe (v : AddValuation K (WithTop ℤ))
    (p : ℕ) (x : K) : Prop :=
  0 ≤ v x ∧ ∀ (Q : Polynomial ℚ) (b : ℕ),
    v ((Q.map (algebraMap ℚ K)).eval (x / (p : K) ^ b)) ≤
      v ((Q.map (algebraMap ℚ K)).eval x)

end DVR

end CatalanCore.Uniform.Content.Generic.UR
