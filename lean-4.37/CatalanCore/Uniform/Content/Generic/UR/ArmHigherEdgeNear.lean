module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedValuation
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherBordered
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
public import CatalanCore.Uniform.Content.Generic.UR.GaussFieldInt
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerPrime
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- A nonzero common-residue node difference costs one valuation in the bulk range. -/
private theorem near_divisor_bound {K : Type*} [Field K] [CharZero K]
    {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    {z z' : ℤ} (hne : z ≠ z') (hspan : (z' - z).natAbs < p ^ 2)
    (hres : z % p = z' % p) (a : K) (far : ℕ) (hfar : 1 ≤ far)
    (hnum : ((far : ℤ) : WithTop ℤ) ≤ v (((z' - z : ℤ) : K) * a)) :
    (((far - 1 : ℕ) : ℤ) : WithTop ℤ) ≤ v a := by
  have hdiff : v ((z' - z : ℤ) : K) = 1 := by
    simpa only [hres, if_true, Nat.cast_one] using
      (translatedLownerInt_sub_val hp hpv hne hspan)
  rw [AddValuation.map_mul, hdiff] at hnum
  cases hva : v a with
  | top => exact le_top
  | coe va =>
    rw [hva] at hnum
    norm_cast at hnum ⊢
    omega

/-- Vanishing of a known leading term converts first-digit congruence into a unit gain. -/
private theorem near_zero_leading {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (a leading : K)
    (hcongr : (1 : WithTop ℤ) ≤ v (a - leading)) (hzero : leading = 0) :
    (1 : WithTop ℤ) ≤ v a := by
  simpa only [hzero, sub_zero] using hcongr

/-- Combine the node-divisor and leading-Schur gains, capped by the far score. -/
private theorem near_combine {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (a : K)
    (far near schur : ℕ)
    (hnear : ((near : ℤ) : WithTop ℤ) ≤ v a)
    (hschur : ((schur : ℤ) : WithTop ℤ) ≤ v a) :
    (((min far (max near schur) : ℕ) : ℤ) : WithTop ℤ) ≤ v a := by
  have hmax : (((max near schur : ℕ) : ℤ) : WithTop ℤ) ≤ v a := by
    rcases le_total near schur with h | h
    · simpa only [max_eq_right h] using hschur
    · simpa only [max_eq_left h] using hnear
  apply le_trans _ hmax
  exact_mod_cast min_le_right far (max near schur)

noncomputable def armHigherNearLeading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) : Polynomial ℚ :=
  let vr := armHigherProjectDigits D M u x Q true R
  let vc := armHigherProjectDigits D M u x Q false C
  vr.leading.1 * vc.leading.2 - vr.leading.2 * vc.leading.1

noncomputable def armHigherNearFirst (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) : Polynomial ℚ :=
  let vr := armHigherProjectDigits D M u x Q true R
  let vc := armHigherProjectDigits D M u x Q false C
  (vr.leading.1 * vc.first.2 - vr.leading.2 * vc.first.1) +
    (vr.first.1 * vc.leading.2 - vr.first.2 * vc.leading.1)

noncomputable def armHigherNearScore (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) : ℕ := by
  classical
  let far := armHigherFarScore D M u x Q R C
  let near := if R.period = C.period then 0 else far - 1
  let schur := if armHigherLeadingSchur D M u x Q R C = 0 then 1 else 0
  exact min far (max near schur)

/-- P2. The native near-edge bound from explicit projected two-digit and leading-Schur
comparisons. The comparison hypotheses are discharged by the pivot/fold producer (C-NOWAIT).
`alpha` and `beta` allow the integral scalar correction to the projected mixed wedge. -/
theorem armHigherEdge_near (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (hAdmit : armHigherPivotAdmitted D M (p % armConductor D) ((p : ℚ) / n) Q)
    (hRow : ∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
      (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1.get a = R)
    (hCol : ∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
      (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2.get b = C)
    (hCell : R.cell = C.cell ∧ R.parity = C.parity) :
    let v := GaussField.gaussVal p Unit
    let A := armHigherBorderedMatrix D M n deleted p Q z
    let B := armHigherBorderedPivotMatrix D M n p Q z
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0, false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0, false)).1
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
    let d := ev (armHigherPivotDet D M (p % armConductor D) ((p : ℚ) / n) Q R.cell R.parity)
    let L := ev (armHigherNearLeading D M (p % armConductor D) ((p : ℚ) / n) Q R C)
    let F := ev (armHigherNearFirst D M (p % armConductor D) ((p : ℚ) / n) Q R C)
    wr % p = wc % p → wr / p = R.period → wc / p = C.period →
    ((wc : ℤ) - (wr : ℤ)).natAbs < p ^ 2 →
    0 ≤ v (A i j) → v B.det = 0 → v d = 0 →
    0 ≤ v L → 0 ≤ v F → ∀ alpha beta : GaussField.GaussK p Unit,
    0 ≤ v alpha → 0 ≤ v beta →
    (2 : WithTop ℤ) ≤ v (d ^ 4 * (((wc : ℤ) - (wr : ℤ) : ℤ) : GaussField.GaussK p Unit) *
      A i j / (p : GaussField.GaussK p Unit) - alpha * L -
        (p : GaussField.GaussK p Unit) * (alpha * F + beta * L)) →
    (1 : WithTop ℤ) ≤ v (d * A i j - ev (armHigherLeadingSchur D M
      (p % armConductor D) ((p : ℚ) / n) Q R C)) →
    (((armHigherNearScore D M (p % armConductor D) ((p : ℚ) / n) Q R C : ℕ) : ℤ) : WithTop ℤ) ≤
      v (A i j) := by
  classical
  dsimp only
  intro hres hwr hwc hspan hIntegral hPivotUnit hd hL hF alpha beta hAlpha hBeta hDigits hSchur
  let v := GaussField.gaussVal p Unit
  let A := armHigherBorderedMatrix D M n deleted p Q z
  let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0, false)).1
  let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0, false)).1
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
  let d := ev (armHigherPivotDet D M (p % armConductor D) ((p : ℚ) / n) Q R.cell R.parity)
  let L := ev (armHigherNearLeading D M (p % armConductor D) ((p : ℚ) / n) Q R C)
  let F := ev (armHigherNearFirst D M (p % armConductor D) ((p : ℚ) / n) Q R C)
  let far := armHigherFarScore D M (p % armConductor D) ((p : ℚ) / n) Q R C
  let N := d ^ 4 * (((wc : ℤ) - (wr : ℤ) : ℤ) : GaussField.GaussK p Unit) *
    A i j / (p : GaussField.GaussK p Unit)
  have hpv := gaussVal_padicVal p Unit
  have hP : v (p : GaussField.GaussK p Unit) = 1 :=
    lownerPrime_val (R := GaussField.GaussInt p Unit) Fact.out hpv
  have hAlphaL : 0 ≤ v (alpha * L) := by
    rw [AddValuation.map_mul]
    exact add_nonneg hAlpha hL
  have hFirst : 0 ≤ v (alpha * F + beta * L) := by
    have hAF : 0 ≤ v (alpha * F) := by
      rw [AddValuation.map_mul]
      exact add_nonneg hAlpha hF
    have hBL : 0 ≤ v (beta * L) := by
      rw [AddValuation.map_mul]
      exact add_nonneg hBeta hL
    exact (le_min hAF hBL).trans (v.map_add _ _)
  have hExpansion := edgeFar_expansion_bound v (p : GaussField.GaussK p Unit)
    N (alpha * L) (alpha * F + beta * L) hP hAlphaL hFirst hDigits
  have hp0 : (p : GaussField.GaussK p Unit) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hN : (p : GaussField.GaussK p Unit) * N =
      d ^ 4 * (((wc : ℤ) - (wr : ℤ) : ℤ) : GaussField.GaussK p Unit) * A i j := by
    dsimp only [N]
    field_simp
  rw [hN] at hExpansion
  have hLeadingZero (h : armHigherNearLeading D M (p % armConductor D)
      ((p : ℚ) / n) Q R C = 0) : L = 0 := by
    dsimp only [L]
    rw [h, map_zero]
  have hFirstZero (h : armHigherNearFirst D M (p % armConductor D)
      ((p : ℚ) / n) Q R C = 0) : F = 0 := by
    dsimp only [F]
    rw [h, map_zero]
  have hNumerator : ((far : ℤ) : WithTop ℤ) ≤
      v (d ^ 4 * (((wc : ℤ) - (wr : ℤ) : ℤ) : GaussField.GaussK p Unit) * A i j) := by
    change (((if armHigherNearLeading D M (p % armConductor D) ((p : ℚ) / n) Q R C ≠ 0
      then 1 else if armHigherNearFirst D M (p % armConductor D) ((p : ℚ) / n) Q R C ≠ 0
      then 2 else 3 : ℕ) : ℤ) : WithTop ℤ) ≤ _
    split_ifs with hlead hfirst
    · exact hExpansion.1
    · have hzero := hLeadingZero (not_ne_iff.mp hlead)
      exact hExpansion.2.1 (by rw [hzero, mul_zero])
    · have hzero := hLeadingZero (not_ne_iff.mp hlead)
      have hzero' := hFirstZero (not_ne_iff.mp hfirst)
      exact hExpansion.2.2 (by rw [hzero, mul_zero])
        (by rw [hzero, hzero', mul_zero, mul_zero, add_zero])
  change v d = 0 at hd
  have hd4 : v (d ^ 4) = 0 := by
    rw [AddValuation.map_pow, hd]
    simp
  rw [mul_assoc, AddValuation.map_mul, hd4, zero_add] at hNumerator
  have hNear : (((if R.period = C.period then 0 else far - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      v (A i j) := by
    split_ifs with he
    · exact hIntegral
    · have hne : wr ≠ wc := by
        intro hw
        apply he
        exact hwr.symm.trans ((congrArg (fun w : ℕ => w / p) hw).trans hwc)
      have hneZ : (wr : ℤ) ≠ (wc : ℤ) := by exact_mod_cast hne
      have hresZ : (wr : ℤ) % (p : ℤ) = (wc : ℤ) % (p : ℤ) := by exact_mod_cast hres
      exact near_divisor_bound Fact.out hpv hneZ hspan hresZ (A i j) far
        (armHigherFarScore_bounds D M (p % armConductor D) ((p : ℚ) / n) Q R C).1 hNumerator
  have hSchurScore : (((if armHigherLeadingSchur D M (p % armConductor D)
      ((p : ℚ) / n) Q R C = 0 then 1 else 0 : ℕ) : ℤ) : WithTop ℤ) ≤ v (A i j) := by
    split_ifs with hzero
    · have hgain : (1 : WithTop ℤ) ≤ v (d * A i j) := by
        simpa only [hzero, map_zero, sub_zero] using hSchur
      rw [AddValuation.map_mul, hd, zero_add] at hgain
      simpa using hgain
    · exact hIntegral
  exact near_combine v (A i j) far _ _ hNear hSchurScore


theorem armHigherPivotWeight_of_near (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hCell : R.cell = C.cell ∧ R.parity = C.parity) :
    armHigherPivotWeight D M u x Q R C =
      armHigherOrder D + 1 - armHigherNearScore D M u x Q R C := by
  classical
  unfold armHigherPivotWeight armHigherNearScore armHigherFarScore
  dsimp only
  rw [if_pos hCell]

theorem armHigherNearScore_weight (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hCell : R.cell = C.cell ∧ R.parity = C.parity) :
    armHigherOrder D + 1 - armHigherPivotWeight D M u x Q R C ≤
      armHigherNearScore D M u x Q R C := by
  rw [armHigherPivotWeight_of_near D M u x Q R C hCell]
  omega


end CatalanCore.Uniform.Content.Generic.UR
