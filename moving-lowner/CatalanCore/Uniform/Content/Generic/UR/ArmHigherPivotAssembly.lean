module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherEdgeFar
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherEdgeNear
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Matrix
open scoped BigOperators

/-- The actual complete pivot is square for every enumerated Q in odd characteristic. -/
theorem armHigherPivotNative_square_of_even (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hp : 0 < p) (hpodd : p%2 = 1) (hEven : ∃ m : ℕ, Q.alternatingPeriods = 2*m) :
    (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length := by
  obtain ⟨m,hm⟩ := hEven
  let parity := (n+armModeMoveAt M n 1)%2 == 0
  have hlabel (side : Bool) : armHigherBorderedPivotLabels M n p Q side =
      (⟨0,Q.principalPeriods,2*m,parity,0⟩ : TranslatedLownerPivot).labels p side := by
    simp only [armHigherBorderedPivotLabels,armHigherNativePivot,TranslatedLownerPivot.labels,hm,parity]
  have hlen (side : Bool) : (armHigherBorderedPivotLabels M n p Q side).length =
      p*(Q.principalPeriods+m) := by
    rw [hlabel]
    apply armHigherFoldNative_labels_length _ _ _ _ _ hp hpodd
    rw [← hlabel]
    exact armHigherBorderedPivotLabels_nodup M n p Q side
  rw [hlen,hlen]

/-- Pointwise any-shape Q/F assembly: the actual P3 normalization and assignment
bound feed exactly P4's native count conclusion. The two unfinished producer
conclusions are explicit, rather than assuming a native content lower bound. -/
theorem armHigherPivot_charge_at_of (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) [Fact p.Prime] (deleted : List ℕ) (Q : ArmHigherPivotShape) (B : ℕ)
    (hSupport : armHigherStructuredSupport D) (hProbe : Q.probeDegree ≤ 1)
    (hBalance : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length)
    (ur uc : List ℕ) (hFeasible : armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc)
    (hphysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B)
    (hpivot : Q.principalPeriods+Q.alternatingPeriods ≤ B) :
    let v := GaussField.gaussVal p Unit
    let h := armHigherOrder D+1
    let N := (armNativeFrame D M n deleted (0 : ℚ)).n
    let d := (armHigherBorderedLabels D M n deleted p Q true).length
    let A := armHigherBorderedMatrix D M n deleted p Q (betaGaussX p)
    let rowType := armHigherBorderedRowType D M n deleted p Q
    let colType := armHigherBorderedColType D M n deleted p Q
    v (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0 →
    (∀ i j, 0 ≤ v (A i j)) →
    (∀ (i j : Fin d) a b, rowType i = some a → colType j = some b →
      (((h : ℤ) - (armHigherPivotWeight D M (p%armConductor D) ((p : ℚ)/n) Q
        ((armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a)
        ((armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b) : ℤ)) :
        WithTop ℤ) ≤ v (A i j)) →
    ((∀ i j, 0 ≤ v (A i j)) →
      (∀ (i j : Fin d) a b, rowType i = some a → colType j = some b →
        (((h : ℤ) - (armHigherPivotWeight D M (p%armConductor D) ((p : ℚ)/n) Q
          ((armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a)
          ((armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b) : ℤ)) :
          WithTop ℤ) ≤ v (A i j)) →
      (((h : ℤ)*d - (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ)) -
        (∑ j, (armHigherPivotCountPotential h uc colType j : ℤ))) : WithTop ℤ) ≤ v A.det) →
    ((armHigherBorderedLabels D M n deleted p Q false).length = d →
      N ≤ n+armModeSuffixAt M n →
      (((h : ℤ)*d - (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ)) -
        (∑ j, (armHigherPivotCountPotential h uc colType j : ℤ))) : WithTop ℤ) ≤ v A.det →
      ((-((h*N : ℕ) : ℤ) : WithTop ℤ) + v A.det ≤ armNativeValuation D M n deleted p) →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ)*(armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) Q ur uc : ℝ) -
          (armHigherPivotCountDebit D M B : ℝ) ≤ w) →
    ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      -(n : ℝ)*(armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) Q ur uc : ℝ) -
        (armHigherPivotCountDebit D M B : ℝ) ≤ w := by
  dsimp only
  intro hUnit hIntegral hEdge hAssignment hCount
  have hSquare := armHigherBorderedLabels_length D M n deleted p Q hBalance
  have hDim := armHigherPivotNative_dimension D M n deleted (0 : ℚ)
  have hDet := hAssignment hIntegral hEdge
  have hNative := armHigherBordered_native_bound D M n deleted p Q hSupport hProbe hBalance hUnit
  exact hCount hSquare hDim hDet hNative

/-- The raw projected transport conclusions used by the two native edge lemmas.
No edge score or native content lower bound occurs in this packet. -/
def armHigherProjectedPacket (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) : Prop :=
  let v := GaussField.gaussVal p Unit
  let A := armHigherBorderedMatrix D M n deleted p Q z
  let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
  let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
  let dr := ev (armHigherPivotDet D M (p%armConductor D) ((p : ℚ)/n) Q R.cell R.parity)
  let dc := ev (armHigherPivotDet D M (p%armConductor D) ((p : ℚ)/n) Q C.cell C.parity)
  let vr := armHigherProjectDigits D M (p%armConductor D) ((p : ℚ)/n) Q true R
  let vc := armHigherProjectDigits D M (p%armConductor D) ((p : ℚ)/n) Q false C
  let wedge (a b : Polynomial ℚ × Polynomial ℚ) := a.1*b.2-a.2*b.1
  let leading := ev (wedge vr.leading vc.leading)
  let first := ev (wedge vr.leading vc.first+wedge vr.first vc.leading)
  v dr = 0 ∧ v dc = 0 ∧ 0 ≤ v leading ∧ 0 ≤ v first ∧
    (∃ alpha beta : GaussField.GaussK p Unit,
      0 ≤ v alpha ∧ 0 ≤ v beta ∧
      (2 : WithTop ℤ) ≤ v (dr^2*dc^2*
        (((wc : ℤ)-(wr : ℤ) : ℤ) : GaussField.GaussK p Unit)*A i j /
          (p : GaussField.GaussK p Unit) - alpha*leading -
            (p : GaussField.GaussK p Unit)*(alpha*first+beta*leading))) ∧
    (wr%p = wc%p →
      (R.cell = C.cell ∧ R.parity = C.parity) ∧
      wr/p = R.period ∧ wc/p = C.period ∧
      ((wc : ℤ)-(wr : ℤ)).natAbs < p^2 ∧
      (1 : WithTop ℤ) ≤ v (dr*A i j - ev (armHigherLeadingSchur D M
        (p%armConductor D) ((p : ℚ)/n) Q R C)))

private theorem pivotAssembly_weight_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D+1 := by
  classical
  unfold armHigherPivotWeight
  exact Nat.sub_le _ _

private theorem pivotAssembly_far_weight (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) :
    armHigherOrder D+1-armHigherPivotWeight D M u x Q R C ≤
      armHigherFarScore D M u x Q R C := by
  classical
  unfold armHigherPivotWeight armHigherFarScore
  dsimp only
  split_ifs <;> omega

/-- P1 and P2 give the signed entry debit required by the assignment theorem. -/
theorem armHigherBordered_edge_of_transport (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (hAdmit : armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q)
    (hRow : ∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
      (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a = R)
    (hCol : ∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
      (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b = C)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q z).det = 0)
    (hIntegral : 0 ≤ GaussField.gaussVal p Unit (armHigherBorderedMatrix D M n deleted p Q z i j))
    (hTransport : armHigherProjectedPacket D M n deleted p Q z R C i j) :
    ((((armHigherOrder D+1 : ℕ) : ℤ) -
      (armHigherPivotWeight D M (p%armConductor D) ((p : ℚ)/n) Q R C : ℤ)) : WithTop ℤ) ≤
      GaussField.gaussVal p Unit (armHigherBorderedMatrix D M n deleted p Q z i j) := by
  classical
  dsimp only [armHigherProjectedPacket] at hTransport
  obtain ⟨hdr,hdc,hL,hF,⟨alpha,beta,hAlpha,hBeta,hExpansion⟩,hNear⟩ := hTransport
  have hWeight := pivotAssembly_weight_le D M (p%armConductor D) ((p : ℚ)/n) Q R C
  by_cases hres :
      ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1%p =
        ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1%p
  · obtain ⟨hCell,hwr,hwc,hspan,hSchur⟩ := hNear hres
    have hExpansionNear := hExpansion
    rw [← hCell.1, ← hCell.2] at hExpansionNear
    have hNearBound := armHigherEdge_near D M n deleted p Q z R C i j
      hAdmit hRow hCol hCell hres hwr hwc hspan hIntegral hUnit hdr hL hF
      alpha beta hAlpha hBeta
      (by simpa only [← pow_add, Nat.reduceAdd, armHigherNearLeading, armHigherNearFirst] using hExpansionNear) hSchur
    have hNat := armHigherNearScore_weight D M (p%armConductor D) ((p : ℚ)/n) Q R C hCell
    apply le_trans _ hNearBound
    apply WithTop.coe_le_coe.mpr
    omega
  · have hFarBound := armHigherEdge_far D M n deleted p Q z R C i j
      hAdmit hRow hCol hres hUnit hdr hdc hL hF alpha beta hAlpha hBeta hExpansion
    have hNat := pivotAssembly_far_weight D M (p%armConductor D) ((p : ℚ)/n) Q R C
    apply le_trans _ hFarBound
    apply WithTop.coe_le_coe.mpr
    omega

/-- Exactly the normalized determinant-to-charge conclusion posted by P4. -/
def armHigherPivotCountResult (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (B : ℕ) (ur uc : List ℕ) : Prop :=
  let h := armHigherOrder D+1
  let N := (armNativeFrame D M n deleted (0 : ℚ)).n
  let d := (armHigherBorderedLabels D M n deleted p Q true).length
  let A := armHigherBorderedMatrix D M n deleted p Q (betaGaussX p)
  let v := GaussField.gaussVal p Unit
  let rowType := armHigherBorderedRowType D M n deleted p Q
  let colType := armHigherBorderedColType D M n deleted p Q
  (armHigherBorderedLabels D M n deleted p Q false).length = d →
  N ≤ n+armModeSuffixAt M n →
  (((h : ℤ)*d - (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ)) -
    (∑ j, (armHigherPivotCountPotential h uc colType j : ℤ))) : WithTop ℤ) ≤ v A.det →
  ((-((h*N : ℕ) : ℤ) : WithTop ℤ)+v A.det ≤ armNativeValuation D M n deleted p) →
  ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
    -(n : ℝ)*(armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) Q ur uc : ℝ)-
      (armHigherPivotCountDebit D M B : ℝ) ≤ w


/-- The native label dictionary places the entire required ambient rectangle
inside B periods; all-residue normalized prefixes therefore give its integrality. -/
theorem armHigherBordered_ambient_integral_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hMode : M.Covers D.shifts) (n p B : ℕ) (deleted : List ℕ)
    (Q : ArmHigherPivotShape) (z : K)
    (hSupport : armHigherStructuredSupport D) (hn : 0 < n) (hp : p.Prime)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1) (hz : 0 ≤ v z) (hB : B ≤ p)
    (hPhysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B)
    (hPivot : Q.principalPeriods+Q.alternatingPeriods ≤ B)
    (hPrefix : ∀ r < B, ∀ ω < p, ∀ derivative : Bool,
      0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r*p+ω) : K))) :
    ∀ w ∈ armHigherBorderedPivotLabels M n p Q true ++
        ((armHigherBorderedLabels D M n deleted p Q true).filter fun a => !a.2).map Prod.fst,
    ∀ t ∈ armHigherBorderedPivotLabels M n p Q false ++
        ((armHigherBorderedLabels D M n deleted p Q false).filter fun a => !a.2).map Prod.fst,
      0 ≤ v (armHigherBorderedAmbient D M n p Q z w t) := by
  have hRange : armHigherPivotTypeRange D M ((p : ℚ)/n) Q ≤ B := by
    exact max_le hPhysical hPivot
  have hNode (side : Bool) (w : ℕ)
      (hw : w ∈ armHigherBorderedPivotLabels M n p Q side ++
        ((armHigherBorderedLabels D M n deleted p Q side).filter fun a => !a.2).map Prod.fst) :
      w < B*p := by
    rcases List.mem_append.mp hw with hw | hw
    · have hu := pivotCount_pivot_label_lt Q p ((n+armModeMoveAt M n 1)%2 == 0) side w hw
      exact hu.trans_le (Nat.mul_le_mul_right p hPivot)
    · obtain ⟨label,hlabel,heq⟩ := List.mem_map.mp hw
      have hm := (List.mem_filter.mp hlabel).1
      have hu := pivotCount_residual_period_lt D M hMode n deleted p Q side label.1 label.2
        hn hp.pos hm
      have hd : w/p < B := by rw [← heq]; exact hu.trans_le hRange
      exact (Nat.div_lt_iff_lt_mul hp.pos).mp hd
  intro w hw t ht
  exact armHigherAmbient_integral_in_periods v D M n p B Q z hSupport hp hpv hP hz hB
    hPrefix w t (hNode true w hw) (hNode false t ht)

#print axioms armHigherBordered_ambient_integral_of_prefix

/-- Pointwise Q composition of the actual unit, raw transport and P4 count packet. -/
theorem armHigherPivot_native_at_of (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hMode : M.Covers D.shifts) (n p : ℕ) [Fact p.Prime] (deleted : List ℕ)
    (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M (p%armConductor D) ((p : ℚ)/n))
    (hShape : Q.probeDegree ≤ 1 ∧ ∃ m : ℕ, Q.alternatingPeriods = 2*m)
    (hpodd : p%2 = 1)
    (hAdmit : armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q)
    (hUnit : GaussField.gaussVal p Unit
      (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0)
    (hAmbient :
      ∀ w ∈ armHigherBorderedPivotLabels M n p Q true ++
          ((armHigherBorderedLabels D M n deleted p Q true).filter fun a => !a.2).map Prod.fst,
      ∀ t ∈ armHigherBorderedPivotLabels M n p Q false ++
          ((armHigherBorderedLabels D M n deleted p Q false).filter fun a => !a.2).map Prod.fst,
        0 ≤ GaussField.gaussVal p Unit
          (armHigherBorderedAmbient D M n p Q (betaGaussX p) w t))
    (hTransport : ∀ (R C : ArmHigherResidualType)
      (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a = R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b = C) →
      armHigherProjectedPacket D M n deleted p Q (betaGaussX p) R C i j)
    (ur uc : List ℕ)
    (hFeasible : armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc)
    (hCount : armHigherPivotCountResult D M n deleted p Q
      (armHigherPivotPeriodBound M) ur uc) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      -(n : ℝ)*(armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) Q ur uc : ℝ) -
        (armHigherPivotDebit D M : ℝ) ≤ w := by
  classical
  let v := GaussField.gaussVal p Unit
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  have hp : p.Prime := Fact.out
  have hSupport := (armHigherPivots_guard D M u x hQ).1
  have hBalance := armHigherPivotNative_square_of_even D M n p u x Q hp.pos hpodd hShape.2
  have hSquare := armHigherBorderedLabels_length D M n deleted p Q hBalance
  have hIntegral := armHigherBordered_integral v D M n deleted p Q (betaGaussX p)
    hBalance hSquare hAmbient hUnit
  have hEdge : ∀ (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) a b,
      armHigherBorderedRowType D M n deleted p Q i = some a →
      armHigherBorderedColType D M n deleted p Q j = some b →
      ((((armHigherOrder D+1 : ℕ) : ℤ) -
        (armHigherPivotWeight D M u x Q ((armHigherPivotTypes D M u x Q).1.get a)
          ((armHigherPivotTypes D M u x Q).2.get b) : ℤ)) : WithTop ℤ) ≤
        v (armHigherBorderedMatrix D M n deleted p Q (betaGaussX p) i j) := by
    intro i j a b ha hb
    exact armHigherBordered_edge_of_transport D M n deleted p Q (betaGaussX p) _ _ i j hAdmit
      ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ hUnit (hIntegral i j)
      (hTransport _ _ i j ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩)
  have hPhysical := armHigherPhysicalPeriods_le D M hMode (armHigherPivots_lower D M u x hQ)
  have hPivot := armHigherPivotPeriods_le D M u x hQ
  have hRead := armHigherPivot_charge_at_of D M n p deleted Q (armHigherPivotPeriodBound M)
    hSupport hShape.1 hBalance ur uc hFeasible (by dsimp only [x] at hPhysical; omega) hPivot hUnit hIntegral hEdge
    (by
      intro hi he
      simpa only [armHigherPivotCountPotential,armHigherResidualDebit] using
        armHigherPivotFeasible_det v D M u x Q ur uc hFeasible _ _ _ hi he)
    hCount
  simpa only [armHigherPivotCountDebit,armHigherPivotDebit] using hRead

#print axioms armHigherPivot_native_at_of

/-- The actual native Gauss-unit conclusion, with no polynomial-unit substitution. -/
def armHigherPivotUnitConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n → L*n < (p : ℝ)^2 →
      ∀ Q ∈ armHigherPivots D M (p%armConductor D) ((p : ℚ)/n),
        armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
        GaussField.gaussVal p Unit
          (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0

/-- The remaining uniform raw typed projected transport producer conclusion. -/
def armHigherPivotProjectedConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q ∈ armHigherPivots D M (p%armConductor D) ((p : ℚ)/n),
      armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      GaussField.gaussVal p Unit
        (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0 →
      ∀ (R C : ArmHigherResidualType)
        (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a = R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b = C) →
      armHigherProjectedPacket D M n deleted p Q (betaGaussX p) R C i j

/-- Exactly the current P4 conclusion, with its actual native side conditions. -/
def armHigherPivotCountConclusion (D : TranslatedArmDesign) (M : TranslatedArmMode) : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime] (deleted : List ℕ),
      0 < n → p%2 = 1 → deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q, armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      ∀ ur uc : List ℕ, armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc →
      (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤
        armHigherPivotPeriodBound M) →
      Q.principalPeriods+Q.alternatingPeriods ≤ armHigherPivotPeriodBound M →
      armHigherPivotCountResult D M n deleted p Q (armHigherPivotPeriodBound M) ur uc

/-- Uniform Q assembly. The remaining actual unit and projected transport
producer conclusions are explicit; the prefix-integrality and P3 steps are proved. -/
theorem armHigherPivot_native_bound_at_mode_of (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D)
    (hUnits : ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n → L*n < (p : ℝ)^2 →
      ∀ Q ∈ armHigherPivots D M (p%armConductor D) ((p : ℚ)/n),
        armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
        GaussField.gaussVal p Unit
          (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0)
    (hProjected : ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q ∈ armHigherPivots D M (p%armConductor D) ((p : ℚ)/n),
      armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      GaussField.gaussVal p Unit
        (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0 →
      ∀ (R C : ArmHigherResidualType)
        (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length),
      (∃ a, armHigherBorderedRowType D M n deleted p Q i = some a ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1.get a = R) →
      (∃ b, armHigherBorderedColType D M n deleted p Q j = some b ∧
        (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2.get b = C) →
      armHigherProjectedPacket D M n deleted p Q (betaGaussX p) R C i j)
    (hCounts : ∀ (n p : ℕ) [Fact p.Prime] (deleted : List ℕ),
      0 < n → p%2 = 1 → deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q, armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q →
      ∀ ur uc : List ℕ, armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc →
      (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤
        armHigherPivotPeriodBound M) →
      Q.principalPeriods+Q.alternatingPeriods ≤ armHigherPivotPeriodBound M →
      armHigherPivotCountResult D M n deleted p Q (armHigherPivotPeriodBound M) ur uc) :
    ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q ∈ armHigherPivots D M u.val x, armHigherPivotAdmitted D M u.val x Q →
      ∀ ur uc : List ℕ, armHigherFeasible D M u.val x Q ur uc →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ)*(armHigherPivotCharge D M u.val x Q ur uc : ℝ) -
          (armHigherPivotDebit D M : ℝ) ≤ w := by
  classical
  obtain ⟨lU,hlU,hUnit⟩ := hUnits
  obtain ⟨offset,lT,hlT,hTransport⟩ := hProjected
  let B := armHigherPivotPeriodBound M
  obtain ⟨lP,hlP,hPrefix⟩ := armHigherNativePrefix_leading D hD M hM hSupport B
  let L := max lU (max lT (max lP (((B+3 : ℕ) : ℝ)^2)))
  refine ⟨offset,L,hlU.trans_le (le_max_left _ _),?_⟩
  intro k p inst
  dsimp only
  simp only [ZMod.val_natCast]
  intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ hAdmit ur uc hFeasible
  let n := armScale D k
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  have hMode : M.Covers D.shifts := hD.2.2.2.2.2 M hM
  have hp : p.Prime := Fact.out
  have small {l : ℝ} (hl : l ≤ L) : l*n < (p : ℝ)^2 :=
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)).trans_lt hLarge
  have hNat : (B+3)^2*n < p^2 := by
    exact_mod_cast (small (show (((B+3 : ℕ) : ℝ)^2) ≤ L by simp [L,le_max_iff]))
  have hB : B ≤ p := by
    by_contra hh
    have hb : p < B := by omega
    have h1 : 1 ≤ n := hn
    nlinarith [Nat.pow_le_pow_left (Nat.le_of_lt hb) 2]
  have hp2 : p ≠ 2 := by
    intro heq
    rw [heq] at hNat
    nlinarith [show 1 ≤ n from hn]
  have hpodd : p%2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hShape := armHigherPivots_shape D M u x hQ
  have hPhysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1 ≤ B := by
    have h := armHigherPhysicalPeriods_le D M hMode (armHigherPivots_lower D M u x hQ)
    omega
  have hPivot := armHigherPivotPeriods_le D M u x hQ
  have hu := hUnit k p hn (small (le_max_left _ _)) Q hQ hAdmit
  have hpv := gaussVal_padicVal p Unit
  have hP : GaussField.gaussVal p Unit (p : GaussField.GaussK p Unit) = 1 := by
    rw [hpv.nat p hp.pos,Nat.Prime.multiplicity_self]
    rfl
  have hAmbient := armHigherBordered_ambient_integral_of_prefix
    (GaussField.gaussVal p Unit) D M hMode n p B deleted Q (betaGaussX p)
    hSupport hn hp hpv hP (translatedLownerGaussProbe_beta p).1 hB hPhysical hPivot
    (by
      intro r hr ω hω derivative
      exact (hPrefix k p hn (small (by simp [L,le_max_iff])) ω r hω
        (by have hnode := Nat.mul_le_mul_right p (Nat.succ_le_iff.mpr hr)
            simp only [Nat.succ_mul] at hnode
            omega) derivative).2)
  exact armHigherPivot_native_at_of D M hMode n p deleted Q hQ hShape hpodd hAdmit hu
    hAmbient (hTransport k p hn (small (by simp [L,le_max_iff])) hEnd hConductor hBad
      deleted hdel hvalid Q hQ hAdmit hu) ur uc hFeasible
    (hCounts n p deleted hn hpodd hdel hvalid Q hAdmit ur uc hFeasible hPhysical hPivot)

/-- The v2 Q bound for every mode, with the remaining unit, P6 and P4
conclusions supplied explicitly. Unsupported designs have no enumerated Q. -/
theorem armHigherPivot_native_bound_of (D : TranslatedArmDesign) (hD : D.Covers)
    (hUnits : ∀ M ∈ D.modes, armHigherStructuredSupport D →
      armHigherPivotUnitConclusion D M)
    (hProjected : ∀ M ∈ D.modes, armHigherStructuredSupport D →
      armHigherPivotProjectedConclusion D M)
    (hCounts : ∀ M ∈ D.modes, armHigherPivotCountConclusion D M) :
    ∀ M ∈ D.modes,
    ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q ∈ armHigherPivots D M u.val x, armHigherPivotAdmitted D M u.val x Q →
      ∀ ur uc : List ℕ, armHigherFeasible D M u.val x Q ur uc →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ)*(armHigherPivotCharge D M u.val x Q ur uc : ℝ) -
          (armHigherPivotDebit D M : ℝ) ≤ w := by
  classical
  intro M hM
  by_cases hSupport : armHigherStructuredSupport D
  · exact armHigherPivot_native_bound_at_mode_of D hD M hM hSupport
      (hUnits M hM hSupport) (hProjected M hM hSupport) (hCounts M hM)
  · refine ⟨0,1,by norm_num,?_⟩
    intro k p inst
    dsimp only
    intro hn hLarge hEnd hConductor hBad deleted hdel hvalid Q hQ
    exact False.elim (hSupport (armHigherPivots_guard D M _ _ hQ).1)

#print axioms armHigherPivot_native_bound_at_mode_of
#print axioms armHigherPivot_native_bound_of


/-- The public P4 native count theorem supplies the literal count conclusion. -/
theorem armHigherPivotCountConclusion_of (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    armHigherPivotCountConclusion D M := by
  intro n p inst deleted hn hpodd hdel hvalid Q hAdmit ur uc hFeasible hPhysical hPivot
  exact armHigherPivot_count_native D hD M hM n p deleted hn hpodd hdel hvalid Q
    (armHigherPivotPeriodBound M) ur uc hAdmit hFeasible hPhysical hPivot

#print axioms armHigherPivotCountConclusion_of

theorem armHigherPivot_native_bound_of_unit_projected (D : TranslatedArmDesign) (hD : D.Covers)
    (hUnits : ∀ M ∈ D.modes, armHigherStructuredSupport D →
      armHigherPivotUnitConclusion D M)
    (hProjected : ∀ M ∈ D.modes, armHigherStructuredSupport D →
      armHigherPivotProjectedConclusion D M) :
    ∀ M ∈ D.modes,
    ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := (p : ZMod (armConductor D))
      let x : ℚ := (p : ℚ)/n
      0 < n → L*n < (p : ℝ)^2 → p ≤ n*armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      ∀ Q ∈ armHigherPivots D M u.val x, armHigherPivotAdmitted D M u.val x Q →
      ∀ ur uc : List ℕ, armHigherFeasible D M u.val x Q ur uc →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ)*(armHigherPivotCharge D M u.val x Q ur uc : ℝ) -
          (armHigherPivotDebit D M : ℝ) ≤ w := by
  apply armHigherPivot_native_bound_of D hD hUnits hProjected
  intro M hM
  exact armHigherPivotCountConclusion_of D hD M hM

#print axioms armHigherPivot_native_bound_of_unit_projected

#print axioms armHigherProjectedPacket
#print axioms armHigherBordered_edge_of_transport
#print axioms armHigherPivotCountResult
#print axioms armHigherPivotNative_square_of_even
#print axioms armHigherPivot_charge_at_of

end CatalanCore.Uniform.Content.Generic.UR
