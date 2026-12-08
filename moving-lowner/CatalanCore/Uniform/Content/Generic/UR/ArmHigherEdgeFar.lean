module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPivot
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherBordered
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedValuation
public import CatalanCore.Uniform.Content.Generic.UR.RowL4Gauss

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL




/-- Off-residue native edge estimate from the explicit projected two-digit
comparison. The pivot/fold assembly supplies the digit and Gauss-unit premises. -/
theorem armHigherEdge_far (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (hAdmit : armHigherPivotAdmitted D M (p % armConductor D) ((p : ℚ) / n) Q)
    (hRow : ∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
      (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1.get a = R)
    (hCol : ∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
      (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2.get b = C) :
    let v := GaussField.gaussVal p Unit
    let A := armHigherBorderedMatrix D M n deleted p Q z
    let B := armHigherBorderedPivotMatrix D M n p Q z
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0, false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0, false)).1
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
    let dr := ev (armHigherPivotDet D M (p % armConductor D) ((p : ℚ) / n) Q R.cell R.parity)
    let dc := ev (armHigherPivotDet D M (p % armConductor D) ((p : ℚ) / n) Q C.cell C.parity)
    let vr := armHigherProjectDigits D M (p % armConductor D) ((p : ℚ) / n) Q true R
    let vc := armHigherProjectDigits D M (p % armConductor D) ((p : ℚ) / n) Q false C
    let wedge (a b : Polynomial ℚ × Polynomial ℚ) := a.1 * b.2 - a.2 * b.1
    let L := ev (wedge vr.leading vc.leading)
    let F := ev (wedge vr.leading vc.first + wedge vr.first vc.leading)
    wr % p ≠ wc % p → v B.det = 0 → v dr = 0 → v dc = 0 →
    0 ≤ v L → 0 ≤ v F → ∀ alpha beta : GaussField.GaussK p Unit,
    0 ≤ v alpha → 0 ≤ v beta →
    (2 : WithTop ℤ) ≤ v (dr ^ 2 * dc ^ 2 *
      (((wc : ℤ) - (wr : ℤ) : ℤ) : GaussField.GaussK p Unit) * A i j /
        (p : GaussField.GaussK p Unit) - alpha * L -
          (p : GaussField.GaussK p Unit) * (alpha * F + beta * L)) →
    (((armHigherFarScore D M (p % armConductor D) ((p : ℚ) / n) Q R C : ℕ) : ℤ) : WithTop ℤ) ≤
      v (A i j) := by
  classical
  dsimp only
  let v := GaussField.gaussVal p Unit
  let A := armHigherBorderedMatrix D M n deleted p Q z
  let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0, false)).1
  let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0, false)).1
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
  let dr := ev (armHigherPivotDet D M (p % armConductor D) ((p : ℚ) / n) Q R.cell R.parity)
  let dc := ev (armHigherPivotDet D M (p % armConductor D) ((p : ℚ) / n) Q C.cell C.parity)
  let vr := armHigherProjectDigits D M (p % armConductor D) ((p : ℚ) / n) Q true R
  let vc := armHigherProjectDigits D M (p % armConductor D) ((p : ℚ) / n) Q false C
  let wedge (a b : Polynomial ℚ × Polynomial ℚ) := a.1 * b.2 - a.2 * b.1
  let L := ev (wedge vr.leading vc.leading)
  let F := ev (wedge vr.leading vc.first + wedge vr.first vc.leading)
  intro hResidue _ hdr hdc hL hF alpha beta halpha hbeta hExpansion
  change v dr = 0 at hdr
  change v dc = 0 at hdc
  let delta : GaussField.GaussK p Unit := (((wc : ℤ) - (wr : ℤ) : ℤ) : GaussField.GaussK p Unit)
  let q := dr ^ 2 * dc ^ 2 * delta * A i j / (p : GaussField.GaussK p Unit)
  have hp : p.Prime := Fact.out
  have hP : v (p : GaussField.GaussK p Unit) = 1 := by
    dsimp only [v]
    rw [(gaussVal_padicVal p Unit).nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  have hdelta : v delta = 0 := by
    apply translatedLownerInt_unit (gaussVal_padicVal p Unit)
    intro hd
    have he := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)).symm
    apply hResidue
    exact_mod_cast he
  have hAlphaL : 0 ≤ v (alpha * L) := by
    rw [AddValuation.map_mul]
    exact add_nonneg halpha hL
  have hFirst : 0 ≤ v (alpha * F + beta * L) := by
    have ha : 0 ≤ v (alpha * F) := by rw [AddValuation.map_mul]; exact add_nonneg halpha hF
    have hb : 0 ≤ v (beta * L) := by rw [AddValuation.map_mul]; exact add_nonneg hbeta hL
    exact (le_min ha hb).trans (v.map_add _ _)
  have hBounds := edgeFar_expansion_bound v (p : GaussField.GaussK p Unit)
    q (alpha * L) (alpha * F + beta * L) hP hAlphaL hFirst hExpansion
  have hprod : (p : GaussField.GaussK p Unit) * q = dr ^ 2 * dc ^ 2 * delta * A i j := by
    dsimp only [q]
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
    <;> ring
  have hval : v ((p : GaussField.GaussK p Unit) * q) = v (A i j) := by
    rw [hprod]
    simp only [AddValuation.map_mul, AddValuation.map_pow, hdr, hdc, hdelta,
      nsmul_zero, zero_add]
  rw [hval] at hBounds
  change (((if wedge vr.leading vc.leading ≠ 0 then 1 else
    if wedge vr.leading vc.first + wedge vr.first vc.leading ≠ 0 then 2 else 3 : ℕ) : ℤ) :
      WithTop ℤ) ≤ v (A i j)
  by_cases hLeading : wedge vr.leading vc.leading ≠ 0
  · rw [if_pos hLeading]
    exact hBounds.1
  · rw [if_neg hLeading]
    have hLzero : L = 0 := by dsimp only [L]; rw [not_ne_iff.mp hLeading, map_zero]
    have hAlphaZero : alpha * L = 0 := by rw [hLzero, mul_zero]
    by_cases hFirstPoly : wedge vr.leading vc.first + wedge vr.first vc.leading ≠ 0
    · rw [if_pos hFirstPoly]
      exact hBounds.2.1 hAlphaZero
    · rw [if_neg hFirstPoly]
      have hFzero : F = 0 := by dsimp only [F]; rw [not_ne_iff.mp hFirstPoly, map_zero]
      have hMixedZero : alpha * F + beta * L = 0 := by rw [hFzero, hLzero]; ring
      exact hBounds.2.2 hAlphaZero hMixedZero

#print axioms armHigherEdge_far

end CatalanCore.Uniform.Content.Generic.UR