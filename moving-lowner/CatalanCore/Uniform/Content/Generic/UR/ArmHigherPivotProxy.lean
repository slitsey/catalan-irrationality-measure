module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPivot
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldWeight
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldWeight
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherDegreeOneAdmission
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherDegreeOneAdmission
public import Mathlib.Algebra.DualNumber
import all Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.List.GetD

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL
open scoped Matrix

/-- The explicit half-integral modes of the paper pivot charge. Reference only:
root evaluators use the proved compressed mass/gain formulas. -/
inductive ArmHigherPivotProxyMode where
  | noLow
  | halfLow (period : ℕ)
  | zeroLow (period : ℕ) (sector : Bool)
  deriving DecidableEq

private def proxyCellRows (rows : List ArmHigherResidualType)
    (I : ArmHigherResidueCell) (b : Bool) : List ArmHigherResidualType :=
  rows.filter fun T => T.cell == I && T.parity == b

private def proxyDegreeOne (Q : ArmHigherPivotShape) : Bool :=
  Q.kind == .degreeOne && Q.probeDegree == 1

private def proxyHasHalf (D : TranslatedArmDesign) : Bool :=
  D.shifts.contains (1 / 2)

private def proxySector (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (T : ArmHigherResidualType) : Bool :=
  proxyHasHalf D && decide
    (armHigherResidue x (x / 2 + armModeRankMove M 1 - armModeRankMove M (1 / 2)) ≤
      armHigherCellMid T.cell)

private def proxyReflect (T : ArmHigherResidualType) : ArmHigherResidualType :=
  { T with parity := !T.parity }

/-- The mode keys come from actual solo cells, with the degree-one exceptional
period appended. Repeated keys have no effect on the maximum. -/
def armHigherPivotProxyModes (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) : List ArmHigherPivotProxyMode :=
  let rows := (armHigherPivotTypes D M u x Q).1
  let solo := rows.filter fun T =>
    (rows.filter fun S => S.cell == T.cell).length == 1
  let keys := solo.map ArmHigherResidualType.period ++
    (if proxyDegreeOne Q then [1] else [])
  .noLow :: keys.flatMap fun j => [.halfLow j, .zeroLow j false, .zeroLow j true]

private def proxySymBase (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (hasHalf sector : Bool)
    (mode : ArmHigherPivotProxyMode) (T : ArmHigherResidualType) : ℕ :=
  let own := proxyCellRows rows T.cell T.parity
  let opp := proxyCellRows rows T.cell (!T.parity)
  match mode with
  | .noLow =>
    if proxyDegreeOne Q && (own ++ opp).all (fun S => S.period == 1) then 2
    else if decide (own.length < opp.length) || (own.length == opp.length && !T.parity) then 4
    else 2
  | .halfLow j =>
    if T.period != j then 3
    else if own.length + opp.length == 1 then 1
    else if proxyDegreeOne Q && j == 1 && opp.any (fun S => S.period == j) then
      if opp.any (fun S => S.period != 1) then 3
      else if own.any (fun S => S.period != 1) then 1
      else 2
    else 3
  | .zeroLow j chosen =>
    if T.period != j then 4
    else if opp.any (fun S => S.period == j) then
      if proxyDegreeOne Q && j == 1 then 2 else 3
    else if !opp.isEmpty then 2
    else if !hasHalf || sector == chosen then 0 else 2

/-- Twice the symmetric half-integral variable, including the cubic shift. -/
def armHigherPivotProxySym (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (mode : ArmHigherPivotProxyMode) (T : ArmHigherResidualType) : ℕ :=
  proxySymBase (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
    (proxySector D M x T) mode T + (if armHigherOrder D = 3 then 1 else 0)

/-- Floor on rows and ceiling on parity-reflected columns preserve every
integer edge constraint of the symmetric half-integral modes. -/
def armHigherPivotProxyVector (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (mode : ArmHigherPivotProxyMode) : List ℕ × List ℕ :=
  let ts := armHigherPivotTypes D M u x Q
  (ts.1.map fun T => armHigherPivotProxySym D M u x Q mode T / 2,
   ts.2.map fun T => (armHigherPivotProxySym D M u x Q mode (proxyReflect T) + 1) / 2)

/-- Closed reference family for the exact paper charge; it is not an evaluated
min-cut, inverse, weight table or shape/chamber catalogue. -/
def armHigherPivotProxy (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) : List (List ℕ × List ℕ) :=
  (armHigherPivotProxyModes D M u x Q).map (armHigherPivotProxyVector D M u x Q)

private theorem proxyReflect_reflect (T : ArmHigherResidualType) :
    proxyReflect (proxyReflect T) = T := by
  cases T
  simp [proxyReflect]

private theorem proxy_round_cover (a b w : ℕ) (h : 2 * w ≤ a + b) :
    w ≤ a / 2 + (b + 1) / 2 := by
  omega

private theorem proxySymBase_le (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (hasHalf sector : Bool)
    (mode : ArmHigherPivotProxyMode) (T : ArmHigherResidualType) :
    proxySymBase rows Q hasHalf sector mode T ≤ 4 := by
  cases mode <;> simp only [proxySymBase] <;> split_ifs <;> omega

private theorem proxySym_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (mode : ArmHigherPivotProxyMode) (T : ArmHigherResidualType) :
    armHigherPivotProxySym D M u x Q mode T ≤ 5 := by
  have h := proxySymBase_le (armHigherPivotTypes D M u x Q).1 Q (proxyHasHalf D)
    (proxySector D M x T) mode T
  unfold armHigherPivotProxySym
  split_ifs <;> omega

private theorem proxyVector_lengths (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (mode : ArmHigherPivotProxyMode) :
    (armHigherPivotProxyVector D M u x Q mode).1.length =
      (armHigherPivotTypes D M u x Q).1.length ∧
    (armHigherPivotProxyVector D M u x Q mode).2.length =
      (armHigherPivotTypes D M u x Q).2.length := by
  simp only [armHigherPivotProxyVector, List.length_map, and_self]

/-- Direct source upper bound, with no optimizer, determinant or data premise. -/
private theorem proxyWeight_le_order (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D + 1 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  exact Nat.sub_le _ _

private theorem proxyWeight_far (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity)) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [if_neg hOff]
  split_ifs <;> omega

-- Cleared displacement, projected coefficients and finite mode covers
-- establish the explicit reference family's feasibility below.


/-- Denominator-cleared version of translatedLownerSchur_displacement.
The pivot inverse identities are scaled; no field localization is needed. -/
private theorem proxy_scaledSchur_displacement {K P I J G : Type*} [CommRing K]
    [Fintype P] [Fintype I] [Fintype J] [Fintype G] [DecidableEq P]
    (d : K) (A E R₀ C₀ : Matrix P P K) (B : Matrix P J K) (C : Matrix I P K)
    (D : Matrix I J K) (R₁ : Matrix I I K) (C₁ : Matrix J J K)
    (U₀ : Matrix P G K) (U₁ : Matrix I G K) (V₀ : Matrix G P K)
    (V₁ : Matrix G J K) (W : Matrix G G K)
    (hEA : E * A = d • 1) (hAE : A * E = d • 1)
    (hA : A * C₀ - R₀ * A = U₀ * W * V₀)
    (hB : B * C₁ - R₀ * B = U₀ * W * V₁)
    (hC : C * C₀ - R₁ * C = U₁ * W * V₀)
    (hD : D * C₁ - R₁ * D = U₁ * W * V₁) :
    d • ((d • D - C * E * B) * C₁ - R₁ * (d • D - C * E * B)) =
      (d • U₁ - C * E * U₀) * W * (d • V₁ - V₀ * E * B) := by
  have hi : E * (U₀ * W * V₀) * E = d • (C₀ * E - E * R₀) := by
    calc
      E * (U₀ * W * V₀) * E =
          (E * A) * C₀ * E - E * R₀ * (A * E) := by
        rw [← hA]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = d • (C₀ * E - E * R₀) := by
        rw [hEA, hAE]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_sub]
  have hp :
      (C * E * B) * C₁ - R₁ * (C * E * B) =
        C * E * (B * C₁ - R₀ * B) + (C * C₀ - R₁ * C) * E * B -
          C * (C₀ * E - E * R₀) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hm : d • (C * (C₀ * E - E * R₀) * B) =
      C * (E * (U₀ * W * V₀) * E) * B := by
    calc
      _ = C * (d • (C₀ * E - E * R₀)) * B := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [← hi]
  have hdp : d • ((C * E * B) * C₁ - R₁ * (C * E * B)) =
      d • (C * E * (U₀ * W * V₁)) + d • ((U₁ * W * V₀) * E * B) -
        C * (E * (U₀ * W * V₀) * E) * B := by
    rw [hp, hB, hC, smul_sub, smul_add, hm]
  have hhead : d • ((d • D) * C₁ - R₁ * (d • D)) =
      (d * d) • (U₁ * W * V₁) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul, hD]
  calc
    _ = d • ((d • D) * C₁ - R₁ * (d • D)) -
        d • ((C * E * B) * C₁ - R₁ * (C * E * B)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
      abel
    _ = _ := by
      rw [hhead, hdp]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_add, smul_neg, smul_smul, Matrix.mul_assoc]
      abel

private def proxyDualMatrix {K I J : Type*} [Zero K] (A₀ A₁ : Matrix I J K) :
    Matrix I J (DualNumber K) := fun i j => ⟨A₀ i j, A₁ i j⟩

private theorem proxyDualMatrix_mul {K I J N : Type*} [CommRing K] [Fintype J]
    (A₀ A₁ : Matrix I J K) (B₀ B₁ : Matrix J N K) :
    proxyDualMatrix A₀ A₁ * proxyDualMatrix B₀ B₁ =
      proxyDualMatrix (A₀ * B₀) (A₀ * B₁ + A₁ * B₀) := by
  apply Matrix.ext
  intro i n
  apply TrivSqZeroExt.ext
  · dsimp only [proxyDualMatrix, Matrix.mul_apply]
    rw [TrivSqZeroExt.fst_sum]
    rfl
  · dsimp only [proxyDualMatrix, Matrix.mul_apply]
    rw [TrivSqZeroExt.snd_sum]
    change (∑ j, (A₀ i j * B₁ j n + A₁ i j * B₀ j n)) =
      (∑ j, A₀ i j * B₁ j n) + ∑ j, A₁ i j * B₀ j n
    exact Finset.sum_add_distrib
/-- First-order adjugate inverse, cleared by the square of the determinant. -/
private theorem proxyDualMatrix_adjugate_left {K P : Type*} [CommRing K]
    [Fintype P] [DecidableEq P] (A₀ A₁ : Matrix P P K) :
    proxyDualMatrix (A₀.det • A₀.adjugate) (-(A₀.adjugate * A₁ * A₀.adjugate)) *
        proxyDualMatrix A₀ A₁ =
      proxyDualMatrix ((A₀.det * A₀.det) • (1 : Matrix P P K)) 0 := by
  rw [proxyDualMatrix_mul]
  congr 1
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
  · simp only [Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    abel

private theorem proxyDualMatrix_adjugate_right {K P : Type*} [CommRing K]
    [Fintype P] [DecidableEq P] (A₀ A₁ : Matrix P P K) :
    proxyDualMatrix A₀ A₁ *
        proxyDualMatrix (A₀.det • A₀.adjugate) (-(A₀.adjugate * A₁ * A₀.adjugate)) =
      proxyDualMatrix ((A₀.det * A₀.det) • (1 : Matrix P P K)) 0 := by
  rw [proxyDualMatrix_mul]
  congr 1
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    abel
private theorem proxy_getD_map {α β : Type*} (ts : List α) (f : α → β)
    (d : β) (i : Fin ts.length) : (ts.map f).getD i.val d = f (ts.get i) := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

/-- The list-index bookkeeping and integral rounding are independent of the
geometric edge proof. -/
private theorem proxyVector_feasible_of_double_cover
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (mode : ArmHigherPivotProxyMode)
    (hH : 2 ≤ armHigherOrder D)
    (hCover : ∀ R ∈ (armHigherPivotTypes D M u x Q).1,
      ∀ C ∈ (armHigherPivotTypes D M u x Q).2,
      2 * armHigherPivotWeight D M u x Q R C ≤
        armHigherPivotProxySym D M u x Q mode R +
          armHigherPivotProxySym D M u x Q mode (proxyReflect C)) :
    armHigherFeasible D M u x Q
      (armHigherPivotProxyVector D M u x Q mode).1
      (armHigherPivotProxyVector D M u x Q mode).2 := by
  dsimp only [armHigherFeasible]
  refine ⟨(proxyVector_lengths D M u x Q mode).1,
    (proxyVector_lengths D M u x Q mode).2, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hv
    have h := proxySym_le D M u x Q mode T
    omega
  · intro v hv
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hv
    have h := proxySym_le D M u x Q mode (proxyReflect T)
    omega
  · intro i j
    dsimp only [armHigherPivotProxyVector]
    rw [proxy_getD_map, proxy_getD_map]
    exact proxy_round_cover _ _ _ (hCover _ (List.get_mem _ _) _ (List.get_mem _ _))
/-- Equal outer label operators kill the Schur displacement. The initial
rank-two pairing is the only residual hypothesis. -/
private theorem proxy_scaled_projection_same_label {K P I J G : Type*} [CommRing K]
    [Fintype P] [Fintype I] [Fintype J] [Fintype G]
    [DecidableEq P] [DecidableEq I] [DecidableEq J]
    (d r : K) (A E R₀ C₀ : Matrix P P K) (B : Matrix P J K) (C : Matrix I P K)
    (U₀ : Matrix P G K) (U₁ : Matrix I G K) (V₀ : Matrix G P K)
    (V₁ : Matrix G J K) (W : Matrix G G K)
    (hEA : E * A = d • 1) (hAE : A * E = d • 1)
    (hA : A * C₀ - R₀ * A = U₀ * W * V₀)
    (hB : B * (r • (1 : Matrix J J K)) - R₀ * B = U₀ * W * V₁)
    (hC : C * C₀ - (r • (1 : Matrix I I K)) * C = U₁ * W * V₀)
    (hZero : U₁ * W * V₁ = 0) :
    (d • U₁ - C * E * U₀) * W * (d • V₁ - V₀ * E * B) = 0 := by
  have hD : (0 : Matrix I J K) * (r • (1 : Matrix J J K)) - (r • (1 : Matrix I I K)) * (0 : Matrix I J K) = U₁ * W * V₁ := by
    simpa using hZero.symm
  rw [← proxy_scaledSchur_displacement d A E R₀ C₀ B C 0 (r • (1 : Matrix I I K)) (r • (1 : Matrix J J K))
    U₀ U₁ V₀ V₁ W hEA hAE hA hB hC hD]
  simp only [smul_zero, zero_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero]

private def proxyDualScalar {K : Type*} (a₀ a₁ : K) : DualNumber K := ⟨a₀, a₁⟩

private theorem proxyDualMatrix_smul {K I J : Type*} [CommRing K]
    (a₀ a₁ : K) (A₀ A₁ : Matrix I J K) :
    (proxyDualScalar a₀ a₁) • proxyDualMatrix A₀ A₁ =
      proxyDualMatrix (a₀ • A₀) (a₀ • A₁ + a₁ • A₀) := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;> rfl

private theorem proxyDualMatrix_sub {K I J : Type*} [CommRing K]
    (A₀ A₁ B₀ B₁ : Matrix I J K) :
    proxyDualMatrix A₀ A₁ - proxyDualMatrix B₀ B₁ =
      proxyDualMatrix (A₀ - B₀) (A₁ - B₁) := rfl

private theorem proxyDualMatrix_projection {K P I G : Type*} [CommRing K]
    [Fintype P] (d : K) (J A₁ : Matrix P P K)
    (C₀ C₁ : Matrix I P K) (U₀ U₁ : Matrix P G K) (G₀ G₁ : Matrix I G K) :
    (proxyDualScalar (d * d) 0) • proxyDualMatrix G₀ G₁ -
      proxyDualMatrix C₀ C₁ * proxyDualMatrix (d • J) (-(J * A₁ * J)) *
        proxyDualMatrix U₀ U₁ =
      proxyDualMatrix ((d * d) • G₀ - d • (C₀ * J * U₀))
        ((d * d) • G₁ - d • (C₀ * J * U₁) +
          C₀ * J * A₁ * J * U₀ - d • (C₁ * J * U₀)) := by
  rw [proxyDualMatrix_smul, proxyDualMatrix_mul, proxyDualMatrix_mul,
    proxyDualMatrix_sub]
  congr 1
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
  · simp only [zero_smul, add_zero, Matrix.mul_neg, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
/-- A rational threshold has exactly one jump in a residue period, at its
actual displaced residue. -/
private theorem proxy_floor_residue {x r a : ℚ} (hx : 0 < x)
    (hr₀ : 0 ≤ r) (hr₁ : r < x) :
    ⌊(r - a) / x⌋ =
      (if armHigherResidue x a ≤ r then 0 else -1) - ⌊a / x⌋ := by
  let z := armHigherResidue x a
  obtain ⟨hz₀, hz₁⟩ := armHigherResidue_bounds hx a
  have he : (r - a) / x = (r - z) / x - (⌊a / x⌋ : ℚ) := by
    dsimp only [z, armHigherResidue]
    field_simp [hx.ne']
    <;> ring
  rw [he, Int.floor_sub_intCast]
  congr 1
  change ⌊(r - z) / x⌋ = if z ≤ r then 0 else -1
  split_ifs with hzr
  · apply Int.floor_eq_iff.mpr
    constructor
    · change (0 : ℚ) ≤ (r - z) / x
      exact div_nonneg (sub_nonneg.mpr hzr) hx.le
    · norm_num only [Int.cast_zero, zero_add]
      change (r - z) / x < 1
      apply (div_lt_iff₀ hx).mpr
      linarith only [hr₁, hz₀]
  · apply Int.floor_eq_iff.mpr
    constructor
    · change (-1 : ℚ) ≤ (r - z) / x
      apply (le_div_iff₀ hx).mpr
      linarith only [hr₀, hz₁]
    · norm_num only [Int.cast_neg, Int.cast_one, neg_add_cancel]
      change (r - z) / x < 0
      exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hzr)) hx

private theorem proxy_floor_same_sector {x r s a : ℚ} (hx : 0 < x)
    (hr₀ : 0 ≤ r) (hr₁ : r < x) (hs₀ : 0 ≤ s) (hs₁ : s < x)
    (hsector : armHigherResidue x a ≤ r ↔ armHigherResidue x a ≤ s) :
    ⌊(r - a) / x⌋ = ⌊(s - a) / x⌋ := by
  rw [proxy_floor_residue hx hr₀ hr₁, proxy_floor_residue hx hs₀ hs₁]
  simp only [hsector]
private theorem proxy_unit_two (D : TranslatedArmDesign) (u : ℕ)
    (hu : u ∈ lownerArmUnits D.shifts) : u.Coprime 2 := by
  have hcop : u.Coprime (lownerArmConductor D.shifts) := by
    unfold lownerArmUnits at hu
    change u.gcd (lownerArmConductor D.shifts) = 1
    simpa using (List.mem_filter.mp hu).2
  have hfold (xs : List ℚ) (q : ℕ) (hq : 2 ∣ q) :
      2 ∣ xs.foldl (fun q s => q.lcm s.den) q := by
    induction xs generalizing q with
    | nil => exact hq
    | cons a xs ih => exact ih _ (hq.trans (Nat.dvd_lcm_left _ _))
  exact hcop.of_dvd_right (hfold D.shifts 2 (dvd_refl _))

private theorem proxyCount_same_sector (period : ℕ) {x r s : ℚ} (g gh : ℚ)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hs₀ : 0 ≤ s) (hs₁ : s < x)
    (hsector : armHigherResidue x (x / 2 + g - gh) ≤ r ↔
      armHigherResidue x (x / 2 + g - gh) ≤ s) :
    ⌊((period : ℚ) * x + r - g + gh) / x + 1 - 1 / 2⌋ =
      ⌊((period : ℚ) * x + s - g + gh) / x + 1 - 1 / 2⌋ := by
  have he (t : ℚ) : ((period : ℚ) * x + t - g + gh) / x + 1 - 1 / 2 =
      (t - (x / 2 + g - gh)) / x + ((period : ℤ) + 1 : ℤ) := by
    push_cast
    field_simp [hx.ne']
    <;> ring
  rw [he, he, Int.floor_add_intCast, Int.floor_add_intCast,
    proxy_floor_same_sector hx hr₀ hr₁ hs₀ hs₁ hsector]

private theorem proxyPrefix_same_sector (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r s : ℚ} (period : ℕ) (first derivative : Bool)
    (hu : u.Coprime 2) (hSupport : armHigherStructuredSupport D)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hs₀ : 0 ≤ s) (hs₁ : s < x)
    (hsector : armHigherResidue x
        (x / 2 + armModeRankMove M 1 - armModeRankMove M (1 / 2)) ≤ r ↔
      armHigherResidue x
        (x / 2 + armModeRankMove M 1 - armModeRankMove M (1 / 2)) ≤ s) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x s period first derivative := by
  apply foldWeightPrefix_congr
  intro t ht _
  rcases hSupport.2.2 t ht with hunit | ⟨_, hhalf, _⟩
  · have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
      obtain ⟨_, hb⟩ := lownerLambdaPoleIndex_bounds (1 : ℚ) u
      norm_num only [Rat.den_one] at hb
      have hp := (lownerLambdaPoleIndex_bounds (1 : ℚ) u).1
      omega
    simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one,
      sub_add_cancel, add_sub_cancel_right]
    exact (foldWeightFloor_unit period hx hr₀ hr₁).trans
      (foldWeightFloor_unit period hx hs₀ hs₁).symm
  · rw [hhalf, armHigherHalfPhase u hu]
    exact proxyCount_same_sector period (armModeRankMove M 1)
      (armModeRankMove M (1 / 2)) hx hr₀ hr₁ hs₀ hs₁ hsector

private theorem proxyPrefix_leading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r s : ℚ} (period : ℕ) (derivative : Bool)
    (hSupport : armHigherStructuredSupport D)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hs₀ : 0 ≤ s) (hs₁ : s < x) :
    armHigherPrefixDigit D M u x r period false derivative =
      armHigherPrefixDigit D M u x s period false derivative := by
  apply foldWeightPrefix_congr
  intro t ht hord
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t ht with hunit | ⟨hH, _, horder⟩
    · exact hunit
    · simp only [Bool.false_eq_true, ite_false, Nat.sub_zero] at hord
      omega
  have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
    obtain ⟨hp, hb⟩ := lownerLambdaPoleIndex_bounds (1 : ℚ) u
    norm_num only [Rat.den_one] at hb
    omega
  simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one,
    sub_add_cancel, add_sub_cancel_right]
  exact (foldWeightFloor_unit period hx hr₀ hr₁).trans
    (foldWeightFloor_unit period hx hs₀ hs₁).symm
private theorem proxyPrefix_proxySector (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (R S : ArmHigherResidualType) (period : ℕ) (first derivative : Bool)
    (hu : u.Coprime 2) (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hr₀ : 0 ≤ armHigherCellMid R.cell) (hr₁ : armHigherCellMid R.cell < x)
    (hs₀ : 0 ≤ armHigherCellMid S.cell) (hs₁ : armHigherCellMid S.cell < x)
    (hsector : proxySector D M x R = proxySector D M x S) :
    armHigherPrefixDigit D M u x (armHigherCellMid R.cell) period first derivative =
      armHigherPrefixDigit D M u x (armHigherCellMid S.cell) period first derivative := by
  by_cases hhalf : (1 / 2 : ℚ) ∈ D.shifts
  · have hcontains : D.shifts.contains (1 / 2) = true := List.contains_iff_mem.mpr hhalf
    apply proxyPrefix_same_sector D M u period first derivative hu hSupport
      hx hr₀ hr₁ hs₀ hs₁
    simpa only [proxySector, proxyHasHalf, hcontains, Bool.true_and,
      decide_eq_decide] using hsector
  · exact foldWeightPrefix_unit_all D M u period first derivative hSupport hhalf
      hx hr₀ hr₁ hs₀ hs₁

private theorem proxy_mid_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) :
    0 ≤ armHigherCellMid I ∧ armHigherCellMid I < x := by
  obtain ⟨hlo, hlt, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  unfold armHigherCellMid
  constructor <;> linarith

private noncomputable def proxyWedge (a b : Polynomial ℚ × Polynomial ℚ) : Polynomial ℚ :=
  a.1 * b.2 - a.2 * b.1

private theorem proxyWeight_far_leading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hL : proxyWedge (armHigherProjectDigits D M u x Q true R).leading
      (armHigherProjectDigits D M u x Q false C).leading = 0) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D - 1 := by
  classical
  unfold proxyWedge at hL
  unfold armHigherPivotWeight
  dsimp only
  rw [if_neg hOff]
  simp only [hL, ne_eq, not_true_eq_false, ite_false]
  split_ifs <;> omega

private theorem proxyWeight_far_digits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hL : proxyWedge (armHigherProjectDigits D M u x Q true R).leading
      (armHigherProjectDigits D M u x Q false C).leading = 0)
    (hF : proxyWedge (armHigherProjectDigits D M u x Q true R).leading
        (armHigherProjectDigits D M u x Q false C).first +
      proxyWedge (armHigherProjectDigits D M u x Q true R).first
        (armHigherProjectDigits D M u x Q false C).leading = 0) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D - 2 := by
  classical
  unfold proxyWedge at hL hF
  unfold armHigherPivotWeight
  dsimp only
  rw [if_neg hOff]
  simp only [hL, hF, ne_eq, not_true_eq_false, ite_false]
  omega
private theorem proxy_pair_wedge (a : Polynomial ℚ × Polynomial ℚ) :
    proxyWedge a a = 0 := by
  unfold proxyWedge
  ring

private theorem proxy_mixed_pair_wedge (a b : Polynomial ℚ × Polynomial ℚ) :
    proxyWedge a b + proxyWedge b a = 0 := by
  unfold proxyWedge
  ring

/-- The opposite-parity case uses the existing exact transpose identity.
Equal-parity projective cancellation is supplied separately by displacement. -/
private theorem proxyProject_opposite_sector (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) {x : ℚ} (Q : ArmHigherPivotShape)
    (R C : ArmHigherResidualType) (hu : u.Coprime 2)
    (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hR : R.cell ∈ armHigherResidueCells D M u x)
    (hC : C.cell ∈ armHigherResidueCells D M u x)
    (hSquare : (armHigherPivotPeriods Q C.parity).2.length =
      (armHigherPivotPeriods Q C.parity).1.length)
    (hp : R.parity = !C.parity) (hj : R.period = C.period) (hb : R.border = C.border)
    (hsector : proxySector D M x R = proxySector D M x C) :
    armHigherProjectDigits D M u x Q true R =
      armHigherProjectDigits D M u x Q false C := by
  obtain ⟨hr₀, hr₁⟩ := proxy_mid_bounds D M u hx hR
  obtain ⟨hc₀, hc₁⟩ := proxy_mid_bounds D M u hx hC
  apply armHigherFoldProject_pair D M u x Q R C hSquare hp hj hb
  intro j first derivative
  exact proxyPrefix_proxySector D M u R C j first derivative hu hSupport hx
    hr₀ hr₁ hc₀ hc₁ hsector

private theorem proxyProject_opposite_leading (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) {x : ℚ} (Q : ArmHigherPivotShape)
    (R C : ArmHigherResidualType) (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hR : R.cell ∈ armHigherResidueCells D M u x)
    (hC : C.cell ∈ armHigherResidueCells D M u x)
    (hSquare : (armHigherPivotPeriods Q C.parity).2.length =
      (armHigherPivotPeriods Q C.parity).1.length)
    (hp : R.parity = !C.parity) (hj : R.period = C.period) (hb : R.border = C.border) :
    (armHigherProjectDigits D M u x Q true R).leading =
      (armHigherProjectDigits D M u x Q false C).leading := by
  obtain ⟨hr₀, hr₁⟩ := proxy_mid_bounds D M u hx hR
  obtain ⟨hc₀, hc₁⟩ := proxy_mid_bounds D M u hx hC
  apply armHigherFoldProject_pair_leading D M u x Q R C hSquare hp hj hb
  intro j derivative
  exact proxyPrefix_leading D M u j derivative hSupport hx hr₀ hr₁ hc₀ hc₁
private theorem proxy_component_first_expand {K P : Type*} [CommRing K] [Fintype P]
    (d a₁ : K) (J A₁ : Matrix P P K) (b₀ b₁ g₀ g₁ : P → K) :
    a₁ * d ^ 2 - b₀ ⬝ᵥ (J *ᵥ (fun i => d * g₁ i - (A₁ *ᵥ (J *ᵥ g₀)) i)) -
        (b₁ ⬝ᵥ (J *ᵥ g₀)) * d =
      (d * d) * a₁ - d * (b₀ ⬝ᵥ (J *ᵥ g₁)) +
        b₀ ⬝ᵥ ((J * A₁ * J) *ᵥ g₀) - d * (b₁ ⬝ᵥ (J *ᵥ g₀)) := by
  change a₁ * d ^ 2 - b₀ ⬝ᵥ (J *ᵥ (d • g₁ - A₁ *ᵥ (J *ᵥ g₀))) -
      (b₁ ⬝ᵥ (J *ᵥ g₀)) * d = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul]
  simp only [smul_eq_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ring

private theorem proxy_row_mul {K P G : Type*} [CommRing K] [Fintype P]
    (b : P → K) (A : Matrix P P K) (U : Matrix P G K) (k : G) :
    ((Matrix.of fun (_ : Unit) i => b i) * A * U) () k =
      b ⬝ᵥ (A *ᵥ fun i => U i k) := by
  rw [Matrix.mul_assoc]
  rfl
/-- The dual projection entries are exactly the two numerator formulas used
by armHigherProjectDigits, before choosing either generator component. -/
private theorem proxyDualMatrix_projection_component {K P G : Type*} [CommRing K]
    [Fintype P] (d : K) (J A₁ : Matrix P P K) (b₀ b₁ : P → K)
    (U₀ U₁ : Matrix P G K) (a₀ a₁ : G → K) (k : G) :
    let F := proxyDualScalar (d * d) 0 •
        proxyDualMatrix (Matrix.of fun (_ : Unit) j => a₀ j) (Matrix.of fun (_ : Unit) j => a₁ j) -
      proxyDualMatrix (Matrix.of fun (_ : Unit) i => b₀ i) (Matrix.of fun (_ : Unit) i => b₁ i) *
        proxyDualMatrix (d • J) (-(J * A₁ * J)) * proxyDualMatrix U₀ U₁
    (TrivSqZeroExt.fst (F () k), TrivSqZeroExt.snd (F () k)) =
      (a₀ k * d ^ 2 - (b₀ ⬝ᵥ (J *ᵥ fun i => U₀ i k)) * d,
       a₁ k * d ^ 2 -
         b₀ ⬝ᵥ (J *ᵥ (fun i => d * U₁ i k - (A₁ *ᵥ (J *ᵥ fun j => U₀ j k)) i)) -
         (b₁ ⬝ᵥ (J *ᵥ fun i => U₀ i k)) * d) := by
  dsimp only
  rw [proxyDualMatrix_projection]
  apply Prod.ext
  · change (d * d) * a₀ k -
        d * (((Matrix.of fun (_ : Unit) i => b₀ i) * J * U₀) () k) = _
    rw [proxy_row_mul]
    ring
  · change (d * d) * a₁ k -
        d * (((Matrix.of fun (_ : Unit) i => b₀ i) * J * U₁) () k) +
        (((Matrix.of fun (_ : Unit) i => b₀ i) * J * A₁ * J * U₀) () k) -
        d * (((Matrix.of fun (_ : Unit) i => b₁ i) * J * U₀) () k) = _
    have hmiddle : ((Matrix.of fun (_ : Unit) i => b₀ i) * J * A₁ * J * U₀) () k =
        b₀ ⬝ᵥ ((J * A₁ * J) *ᵥ fun i => U₀ i k) := by
      simpa only [Matrix.mul_assoc] using proxy_row_mul b₀ (J * A₁ * J) U₀ k
    rw [proxy_row_mul, hmiddle, proxy_row_mul]
    exact (proxy_component_first_expand d (a₁ k) J A₁ b₀ b₁
      (fun i => U₀ i k) (fun i => U₁ i k)).symm
private theorem proxy_skew_apply {K I J : Type*} [CommRing K]
    (U : Matrix I (Fin 2) K) (V : Matrix (Fin 2) J K) (i : I) (j : J) :
    (U * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) * V) i j =
      U i 0 * V 1 j - U i 1 * V 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem proxyEntry_displacement (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (first : Bool) (i j : ℕ) :
    armHigherPivotEntry D M u x Q I first i j * Polynomial.C (j : ℚ) -
      Polynomial.C (i : ℚ) * armHigherPivotEntry D M u x Q I first i j =
      Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid I) j first false -
        armHigherPrefixDigit D M u x (armHigherCellMid I) i first false) := by
  calc
    _ = armHigherPivotEntry D M u x Q I first i j * Polynomial.C ((j : ℚ) - i) := by
      rw [map_sub]
      ring
    _ = _ := by
      by_cases hij : i = j
      · subst j
        simp
      · have hdiff : (j : ℚ) - i ≠ 0 := by
          apply sub_ne_zero.mpr
          intro heq
          apply hij
          exact_mod_cast heq.symm
        rw [armHigherPivotEntry, if_neg hij, ← Polynomial.C_mul, div_mul_cancel₀ _ hdiff]

private noncomputable def proxyNodeEntry (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (first bi bj : Bool) (i j : ℕ) : Polynomial ℚ :=
  if bi then
    if bj then 0 else if !first && i == j then 1 else 0
  else if bj then
    if !first && i == j then 1 else 0
  else armHigherPivotEntry D M u x Q I first i j

/-- Omitted pivot labels have zero generators and a Kronecker attachment.
They satisfy the same displacement identity as physical nodes. -/
private theorem proxyNodeEntry_displacement (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (first bi bj : Bool) (i j : ℕ) :
    proxyNodeEntry D M u x Q I first bi bj i j * Polynomial.C (j : ℚ) -
      Polynomial.C (i : ℚ) * proxyNodeEntry D M u x Q I first bi bj i j =
      if bi || bj then 0 else
        Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid I) j first false -
          armHigherPrefixDigit D M u x (armHigherCellMid I) i first false) := by
  cases bi <;> cases bj
  · exact proxyEntry_displacement D M u x Q I first i j
  all_goals cases first <;> by_cases hij : i = j <;> simp [proxyNodeEntry, hij]
private theorem proxyDualScalar_label {K : Type*} [CommRing K] (a b c e : K) :
    proxyDualScalar a b * proxyDualScalar c 0 -
      proxyDualScalar e 0 * proxyDualScalar a b =
      proxyDualScalar (a * c - e * a) (b * c - e * b) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change (a * 0 + b * c) - (e * b + 0 * a) = b * c - e * b
    ring

private theorem proxyDualScalar_zero {K : Type*} [Zero K] :
    proxyDualScalar (0 : K) 0 = 0 := rfl

private theorem proxyDualScalar_sub {K : Type*} [CommRing K] (a₀ a₁ b₀ b₁ : K) :
    proxyDualScalar a₀ a₁ - proxyDualScalar b₀ b₁ =
      proxyDualScalar (a₀ - b₀) (a₁ - b₁) := rfl

private noncomputable def proxyDualNodeEntry (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (bi bj : Bool) (i j : ℕ) : DualNumber (Polynomial ℚ) :=
  proxyDualScalar (proxyNodeEntry D M u x Q I false bi bj i j)
    (proxyNodeEntry D M u x Q I true bi bj i j)

private noncomputable def proxyDualNodeGenerator (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell)
    (border : Bool) (period : ℕ) : Fin 2 → DualNumber (Polynomial ℚ) :=
  fun k => if border then 0 else if k = 0 then 1 else
    proxyDualScalar
      (Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid I) period false false))
      (Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid I) period true false))

private noncomputable def proxyDualNodeLabel (i : ℕ) : DualNumber (Polynomial ℚ) :=
  proxyDualScalar (Polynomial.C (i : ℚ)) 0

private theorem proxyDualNode_displacement (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (bi bj : Bool) (i j : ℕ) :
    proxyDualNodeEntry D M u x Q I bi bj i j * proxyDualNodeLabel j -
      proxyDualNodeLabel i * proxyDualNodeEntry D M u x Q I bi bj i j =
      proxyDualNodeGenerator D M u x I bi i 0 *
          proxyDualNodeGenerator D M u x I bj j 1 -
        proxyDualNodeGenerator D M u x I bi i 1 *
          proxyDualNodeGenerator D M u x I bj j 0 := by
  unfold proxyDualNodeEntry proxyDualNodeLabel
  rw [proxyDualScalar_label, proxyNodeEntry_displacement, proxyNodeEntry_displacement]
  cases bi <;> cases bj
  · simp only [proxyDualNodeGenerator, Bool.false_eq_true, Bool.false_or, if_false, ite_true,
      if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide), one_mul, mul_one]

    rw [proxyDualScalar_sub, ← map_sub, ← map_sub]
  all_goals simp [proxyDualNodeGenerator, proxyDualScalar_zero]
private noncomputable def proxyDualNodeMatrix {R S : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (r : R → ℕ) (rb : R → Bool) (s : S → ℕ) (sb : S → Bool) :
    Matrix R S (DualNumber (Polynomial ℚ)) :=
  fun i j => proxyDualNodeEntry D M u x Q I (rb i) (sb j) (r i) (s j)

private noncomputable def proxyDualNodeRows {R : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (I : ArmHigherResidueCell) (r : R → ℕ) (rb : R → Bool) :
    Matrix R (Fin 2) (DualNumber (Polynomial ℚ)) :=
  fun i k => proxyDualNodeGenerator D M u x I (rb i) (r i) k

private noncomputable def proxyDualNodeCols {S : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (I : ArmHigherResidueCell) (s : S → ℕ) (sb : S → Bool) :
    Matrix (Fin 2) S (DualNumber (Polynomial ℚ)) :=
  fun k j => proxyDualNodeGenerator D M u x I (sb j) (s j) k

private theorem proxyDualNodeMatrix_displacement {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (r : R → ℕ) (rb : R → Bool) (s : S → ℕ) (sb : S → Bool) :
    proxyDualNodeMatrix D M u x Q I r rb s sb *
        Matrix.diagonal (fun j => proxyDualNodeLabel (s j)) -
      Matrix.diagonal (fun i => proxyDualNodeLabel (r i)) *
        proxyDualNodeMatrix D M u x Q I r rb s sb =
      proxyDualNodeRows D M u x I r rb * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (DualNumber (Polynomial ℚ))) *
        proxyDualNodeCols D M u x I s sb := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, proxy_skew_apply]
  exact proxyDualNode_displacement D M u x Q I (rb i) (sb j) (r i) (s j)

private theorem proxyDualNode_same_initial (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell)
    (j : ℕ) (br bc : Bool) :
    proxyDualNodeRows D M u x I (fun (_ : Unit) => j) (fun _ => br) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (DualNumber (Polynomial ℚ))) *
      proxyDualNodeCols D M u x I (fun (_ : Unit) => j) (fun _ => bc) = 0 := by
  apply Matrix.ext
  intro i k
  rw [proxy_skew_apply]
  cases br <;> cases bc <;>
    simp [proxyDualNodeRows, proxyDualNodeCols, proxyDualNodeGenerator]

private theorem proxyDualMatrix_one {K P : Type*} [CommRing K]
    [DecidableEq P] : proxyDualMatrix (1 : Matrix P P K) 0 = 1 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [proxyDualMatrix, Matrix.one_apply_eq, Matrix.zero_apply]
    rfl
  · simp only [proxyDualMatrix, Matrix.one_apply_ne hij, Matrix.zero_apply]
    rfl

private theorem proxyDualMatrix_scale_one {K P : Type*} [CommRing K]
    [DecidableEq P] (d : K) :
    proxyDualMatrix (d • (1 : Matrix P P K)) 0 =
      proxyDualScalar d 0 • (1 : Matrix P P (DualNumber K)) := by
  rw [← proxyDualMatrix_one, proxyDualMatrix_smul]
  simp only [smul_zero, zero_smul, add_zero]
private noncomputable def proxyLocalMatrix {P : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (first : Bool)
    (r c : P → ℕ) : Matrix P P (Polynomial ℚ) :=
  fun i k => armHigherPivotEntry D M u x Q I first (r i) (c k)

private noncomputable def proxyDualNodeInverse {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ) :
    Matrix P P (DualNumber (Polynomial ℚ)) :=
  let A₀ := proxyLocalMatrix D M u x Q I false r c
  let A₁ := proxyLocalMatrix D M u x Q I true r c
  proxyDualMatrix (A₀.det • A₀.adjugate) (-(A₀.adjugate * A₁ * A₀.adjugate))

private noncomputable def proxyDualNodeScale {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ) :
    DualNumber (Polynomial ℚ) :=
  let A₀ := proxyLocalMatrix D M u x Q I false r c
  proxyDualScalar (A₀.det * A₀.det) 0

/-- Equal-period residual generators pair to zero after the cleared pivot
projection, including either choice of omitted-label border. -/
private theorem proxyDualNode_projected_same {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ)
    (j : ℕ) (br bc : Bool) :
    (proxyDualNodeScale D M u x Q I r c •
        proxyDualNodeRows D M u x I (fun (_ : Unit) => j) (fun _ => br) -
      proxyDualNodeMatrix D M u x Q I (fun (_ : Unit) => j) (fun _ => br) c
        (fun _ => false) * proxyDualNodeInverse D M u x Q I r c *
          proxyDualNodeRows D M u x I r (fun _ => false)) *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (DualNumber (Polynomial ℚ))) *
    (proxyDualNodeScale D M u x Q I r c •
        proxyDualNodeCols D M u x I (fun (_ : Unit) => j) (fun _ => bc) -
      proxyDualNodeCols D M u x I c (fun _ => false) *
        proxyDualNodeInverse D M u x Q I r c *
          proxyDualNodeMatrix D M u x Q I r (fun _ => false)
            (fun (_ : Unit) => j) (fun _ => bc)) = 0 := by
  let A₀ := proxyLocalMatrix D M u x Q I false r c
  let A₁ := proxyLocalMatrix D M u x Q I true r c
  have hEA : proxyDualNodeInverse D M u x Q I r c *
      proxyDualNodeMatrix D M u x Q I r (fun _ => false) c (fun _ => false) =
      proxyDualNodeScale D M u x Q I r c • 1 := by
    change proxyDualMatrix (A₀.det • A₀.adjugate) (-(A₀.adjugate * A₁ * A₀.adjugate)) *
      proxyDualMatrix A₀ A₁ = proxyDualScalar (A₀.det * A₀.det) 0 • 1
    rw [proxyDualMatrix_adjugate_left, proxyDualMatrix_scale_one]
  have hAE : proxyDualNodeMatrix D M u x Q I r (fun _ => false) c (fun _ => false) *
      proxyDualNodeInverse D M u x Q I r c =
      proxyDualNodeScale D M u x Q I r c • 1 := by
    change proxyDualMatrix A₀ A₁ *
      proxyDualMatrix (A₀.det • A₀.adjugate) (-(A₀.adjugate * A₁ * A₀.adjugate)) =
        proxyDualScalar (A₀.det * A₀.det) 0 • 1
    rw [proxyDualMatrix_adjugate_right, proxyDualMatrix_scale_one]
  have hdiag : Matrix.diagonal (fun (_ : Unit) => proxyDualNodeLabel j) =
      proxyDualNodeLabel j • (1 : Matrix Unit Unit (DualNumber (Polynomial ℚ))) := by
    apply Matrix.ext
    intro a b
    cases a
    cases b
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  apply proxy_scaled_projection_same_label
    (proxyDualNodeScale D M u x Q I r c) (proxyDualNodeLabel j)
    (proxyDualNodeMatrix D M u x Q I r (fun _ => false) c (fun _ => false))
    (proxyDualNodeInverse D M u x Q I r c)
    (Matrix.diagonal fun i => proxyDualNodeLabel (r i))
    (Matrix.diagonal fun k => proxyDualNodeLabel (c k)) _ _ _ _ _ _ _ hEA hAE
  · exact proxyDualNodeMatrix_displacement D M u x Q I r (fun _ => false)
      c (fun _ => false)
  · simpa only [hdiag] using proxyDualNodeMatrix_displacement D M u x Q I
      r (fun _ => false) (fun (_ : Unit) => j) (fun _ => bc)
  · simpa only [hdiag] using proxyDualNodeMatrix_displacement D M u x Q I
      (fun (_ : Unit) => j) (fun _ => br) c (fun _ => false)
  · exact proxyDualNode_same_initial D M u x I j br bc
private noncomputable def proxyDualProjectedRow {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ)
    (j : ℕ) (border : Bool) : Fin 2 → DualNumber (Polynomial ℚ) :=
  fun k => (proxyDualNodeScale D M u x Q I r c •
      proxyDualNodeRows D M u x I (fun (_ : Unit) => j) (fun _ => border) -
    proxyDualNodeMatrix D M u x Q I (fun (_ : Unit) => j) (fun _ => border) c
      (fun _ => false) * proxyDualNodeInverse D M u x Q I r c *
        proxyDualNodeRows D M u x I r (fun _ => false)) () k

private noncomputable def proxyDualProjectedCol {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ)
    (j : ℕ) (border : Bool) : Fin 2 → DualNumber (Polynomial ℚ) :=
  fun k => (proxyDualNodeScale D M u x Q I r c •
      proxyDualNodeCols D M u x I (fun (_ : Unit) => j) (fun _ => border) -
    proxyDualNodeCols D M u x I c (fun _ => false) *
      proxyDualNodeInverse D M u x Q I r c *
        proxyDualNodeMatrix D M u x Q I r (fun _ => false)
          (fun (_ : Unit) => j) (fun _ => border)) k ()

private theorem proxyDualProjected_wedge {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ)
    (j : ℕ) (br bc : Bool) :
    proxyDualProjectedRow D M u x Q I r c j br 0 *
        proxyDualProjectedCol D M u x Q I r c j bc 1 -
      proxyDualProjectedRow D M u x Q I r c j br 1 *
        proxyDualProjectedCol D M u x Q I r c j bc 0 = 0 := by
  have h := congrArg (fun (A : Matrix Unit Unit (DualNumber (Polynomial ℚ))) => A () ())
    (proxyDualNode_projected_same D M u x Q I r c j br bc)
  rw [proxy_skew_apply] at h
  exact h

private theorem proxyDualWedge_coefficients {K : Type*} [CommRing K]
    (l r : Fin 2 → DualNumber K) (h : l 0 * r 1 - l 1 * r 0 = 0) :
    TrivSqZeroExt.fst (l 0) * TrivSqZeroExt.fst (r 1) -
        TrivSqZeroExt.fst (l 1) * TrivSqZeroExt.fst (r 0) = 0 ∧
      (TrivSqZeroExt.fst (l 0) * TrivSqZeroExt.snd (r 1) -
        TrivSqZeroExt.fst (l 1) * TrivSqZeroExt.snd (r 0)) +
      (TrivSqZeroExt.snd (l 0) * TrivSqZeroExt.fst (r 1) -
        TrivSqZeroExt.snd (l 1) * TrivSqZeroExt.fst (r 0)) = 0 := by
  constructor
  · have hf := congrArg TrivSqZeroExt.fst h
    simpa only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_zero] using hf
  · have hs := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul,
      TrivSqZeroExt.snd_zero] at hs
    linear_combination hs
private noncomputable def proxyNodeGamma (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell)
    (first : Bool) (period : ℕ) (k : Fin 2) : Polynomial ℚ :=
  if k = 0 then (if first then 0 else 1) else
    Polynomial.C (armHigherPrefixDigit D M u x (armHigherCellMid I) period first false)

private theorem proxyDualNodeRows_digits {P : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (I : ArmHigherResidueCell) (r : P → ℕ) (rb : P → Bool) :
    proxyDualNodeRows D M u x I r rb =
      proxyDualMatrix
        (fun i k => if rb i then 0 else proxyNodeGamma D M u x I false (r i) k)
        (fun i k => if rb i then 0 else proxyNodeGamma D M u x I true (r i) k) := by
  apply Matrix.ext
  intro i k
  cases h : rb i <;> fin_cases k <;>
    simp [proxyDualNodeRows, proxyDualNodeGenerator, proxyNodeGamma,
      proxyDualMatrix, h, proxyDualScalar] <;> rfl
private theorem proxyDualNodeMatrix_digits {R S : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (r : R → ℕ) (rb : R → Bool) (s : S → ℕ) (sb : S → Bool) :
    proxyDualNodeMatrix D M u x Q I r rb s sb =
      proxyDualMatrix
        (fun i j => proxyNodeEntry D M u x Q I false (rb i) (sb j) (r i) (s j))
        (fun i j => proxyNodeEntry D M u x Q I true (rb i) (sb j) (r i) (s j)) := rfl
private noncomputable def proxyRawProjectComponent {P : Type*}
    [Fintype P] [DecidableEq P] (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (r c : P → ℕ) (j : ℕ) (border : Bool) (k : Fin 2) : Polynomial ℚ × Polynomial ℚ :=
  let A₀ := proxyLocalMatrix D M u x Q I false r c
  let A₁ := proxyLocalMatrix D M u x Q I true r c
  let d := A₀.det
  let J := A₀.adjugate
  let g₀ p := proxyNodeGamma D M u x I false p k
  let g₁ p := proxyNodeGamma D M u x I true p k
  let U₀ := J *ᵥ fun i => g₀ (r i)
  let U₁ := J *ᵥ fun i => d * g₁ (r i) - (A₁ *ᵥ U₀) i
  let b₀ i := proxyNodeEntry D M u x Q I false border false j (c i)
  let b₁ i := proxyNodeEntry D M u x Q I true border false j (c i)
  ((if border then 0 else g₀ j) * d ^ 2 - (b₀ ⬝ᵥ U₀) * d,
    (if border then 0 else g₁ j) * d ^ 2 - b₀ ⬝ᵥ U₁ - (b₁ ⬝ᵥ U₀) * d)

private theorem proxyDualProjectedRow_digits {P : Type*}
    [Fintype P] [DecidableEq P] (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (r c : P → ℕ) (j : ℕ) (border : Bool) (k : Fin 2) :
    (TrivSqZeroExt.fst (proxyDualProjectedRow D M u x Q I r c j border k),
      TrivSqZeroExt.snd (proxyDualProjectedRow D M u x Q I r c j border k)) =
      proxyRawProjectComponent D M u x Q I r c j border k := by
  let A₀ := proxyLocalMatrix D M u x Q I false r c
  let A₁ := proxyLocalMatrix D M u x Q I true r c
  let g₀ := proxyNodeGamma D M u x I false
  let g₁ := proxyNodeGamma D M u x I true
  have h := proxyDualMatrix_projection_component A₀.det A₀.adjugate A₁
    (fun i => proxyNodeEntry D M u x Q I false border false j (c i))
    (fun i => proxyNodeEntry D M u x Q I true border false j (c i))
    (fun i k => g₀ (r i) k) (fun i k => g₁ (r i) k)
    (fun k => if border then 0 else g₀ j k)
    (fun k => if border then 0 else g₁ j k) k
  simp only [proxyDualProjectedRow, proxyDualNodeScale, proxyDualNodeInverse,
    proxyDualNodeRows_digits, Bool.false_eq_true, ite_false,
    proxyDualNodeMatrix_digits, proxyRawProjectComponent, Matrix.of, A₀, A₁, g₀, g₁] at h ⊢
  convert h using 1 <;> with_unfolding_all rfl
private theorem proxyProject_row_raw (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType) :
    let rows := (armHigherPivotPeriods Q T.parity).1
    let cols := (armHigherPivotPeriods Q T.parity).2
    let r (i : Fin rows.length) := rows.getD i.val 0
    let c (i : Fin rows.length) := cols.getD i.val 0
    let A₀ := proxyLocalMatrix D M u x Q T.cell false r c
    let component := proxyRawProjectComponent D M u x Q T.cell r c T.period T.border
    armHigherProjectDigits D M u x Q true T =
      ⟨A₀.det ^ 2, ((component 0).1, (component 1).1),
        ((component 0).2, (component 1).2)⟩ := by
  have hget (ts : List ℕ) (i : Fin ts.length) : ts.get i = ts.getD i.val 0 :=
    (List.getD_eq_get ts 0 i).symm
  dsimp only
  simp only [armHigherProjectDigits, armHigherLocalPivot, proxyRawProjectComponent,
    proxyLocalMatrix, proxyNodeGamma, proxyNodeEntry, armHigherBorderDigit,
    ite_true, Bool.false_eq_true, ite_false, Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, hget]
  norm_num only
  with_unfolding_all rfl

private theorem proxyProject_row_digits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType) :
    let rows := (armHigherPivotPeriods Q T.parity).1
    let cols := (armHigherPivotPeriods Q T.parity).2
    let r (i : Fin rows.length) := rows.getD i.val 0
    let c (i : Fin rows.length) := cols.getD i.val 0
    let L := proxyDualProjectedRow D M u x Q T.cell r c T.period T.border
    (armHigherProjectDigits D M u x Q true T).leading =
        (TrivSqZeroExt.fst (L 0), TrivSqZeroExt.fst (L 1)) ∧
      (armHigherProjectDigits D M u x Q true T).first =
        (TrivSqZeroExt.snd (L 0), TrivSqZeroExt.snd (L 1)) := by
  let rows := (armHigherPivotPeriods Q T.parity).1
  let cols := (armHigherPivotPeriods Q T.parity).2
  let r (i : Fin rows.length) := rows.getD i.val 0
  let c (i : Fin rows.length) := cols.getD i.val 0
  have h₀ := proxyDualProjectedRow_digits D M u x Q T.cell r c T.period T.border 0
  have h₁ := proxyDualProjectedRow_digits D M u x Q T.cell r c T.period T.border 1
  rw [proxyProject_row_raw]
  constructor
  · exact Prod.ext (congrArg Prod.fst h₀).symm (congrArg Prod.fst h₁).symm
  · exact Prod.ext (congrArg Prod.snd h₀).symm (congrArg Prod.snd h₁).symm
private theorem proxyNodeEntry_symm (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (first bi bj : Bool) (i j : ℕ) :
    proxyNodeEntry D M u x Q I first bi bj i j =
      proxyNodeEntry D M u x Q I first bj bi j i := by
  cases bi <;> cases bj
  · exact armHigherFoldEntry_symm D M u x Q I first i j
  all_goals
    have hb : (i == j) = (j == i) := by
      by_cases hij : i = j
      · subst j; rfl
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    cases first <;> simp [proxyNodeEntry, hb]

private theorem proxyDualNodeEntry_symm (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (bi bj : Bool) (i j : ℕ) :
    proxyDualNodeEntry D M u x Q I bi bj i j =
      proxyDualNodeEntry D M u x Q I bj bi j i := by
  unfold proxyDualNodeEntry
  rw [proxyNodeEntry_symm D M u x Q I false bi bj i j,
    proxyNodeEntry_symm D M u x Q I true bi bj i j]

private theorem proxyDualNodeMatrix_transpose {R S : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (r : R → ℕ) (rb : R → Bool) (s : S → ℕ) (sb : S → Bool) :
    (proxyDualNodeMatrix D M u x Q I r rb s sb).transpose =
      proxyDualNodeMatrix D M u x Q I s sb r rb := by
  apply Matrix.ext
  intro i j
  exact proxyDualNodeEntry_symm D M u x Q I (rb j) (sb i) (r j) (s i)

private theorem proxyDualNodeRows_transpose {R : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (I : ArmHigherResidueCell) (r : R → ℕ) (rb : R → Bool) :
    (proxyDualNodeRows D M u x I r rb).transpose =
      proxyDualNodeCols D M u x I r rb := rfl

private theorem proxyLocalMatrix_swap {P : Type*}
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (first : Bool) (r c : P → ℕ) :
    proxyLocalMatrix D M u x Q I first c r =
      (proxyLocalMatrix D M u x Q I first r c).transpose := by
  apply Matrix.ext
  intro i j
  exact armHigherFoldEntry_symm D M u x Q I first (c i) (r j)

private theorem proxyDualNodeScale_swap {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ) :
    proxyDualNodeScale D M u x Q I c r = proxyDualNodeScale D M u x Q I r c := by
  unfold proxyDualNodeScale
  dsimp only
  rw [proxyLocalMatrix_swap D M u x Q I false r c, Matrix.det_transpose]

private theorem proxyDualMatrix_transpose {K P : Type*} [Zero K]
    (A₀ A₁ : Matrix P P K) :
    (proxyDualMatrix A₀ A₁).transpose = proxyDualMatrix A₀.transpose A₁.transpose := rfl

private theorem proxyDualNodeInverse_swap {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ) :
    proxyDualNodeInverse D M u x Q I c r =
      (proxyDualNodeInverse D M u x Q I r c).transpose := by
  unfold proxyDualNodeInverse
  dsimp only
  rw [proxyLocalMatrix_swap D M u x Q I false r c,
    proxyLocalMatrix_swap D M u x Q I true r c, Matrix.det_transpose,
    ← Matrix.adjugate_transpose, proxyDualMatrix_transpose]
  simp only [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.mul_assoc]
private theorem proxyDualProjectedCol_swap {P : Type*} [Fintype P] [DecidableEq P]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (r c : P → ℕ)
    (j : ℕ) (border : Bool) :
    proxyDualProjectedCol D M u x Q I r c j border =
      proxyDualProjectedRow D M u x Q I c r j border := by
  funext k
  have h :
      (proxyDualNodeScale D M u x Q I c r •
          proxyDualNodeRows D M u x I (fun (_ : Unit) => j) (fun _ => border) -
        proxyDualNodeMatrix D M u x Q I (fun (_ : Unit) => j) (fun _ => border) r
          (fun _ => false) * proxyDualNodeInverse D M u x Q I c r *
            proxyDualNodeRows D M u x I c (fun _ => false)).transpose =
      proxyDualNodeScale D M u x Q I r c •
          proxyDualNodeCols D M u x I (fun (_ : Unit) => j) (fun _ => border) -
        proxyDualNodeCols D M u x I c (fun _ => false) *
          proxyDualNodeInverse D M u x Q I r c *
            proxyDualNodeMatrix D M u x Q I r (fun _ => false)
              (fun (_ : Unit) => j) (fun _ => border) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      proxyDualNodeRows_transpose, proxyDualNodeMatrix_transpose,
      proxyDualNodeInverse_swap D M u x Q I r c,
      proxyDualNodeScale_swap D M u x Q I r c, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  exact congrArg (fun A => A k ()) h.symm

private theorem proxyProject_col_raw (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType) :
    let rows := (armHigherPivotPeriods Q T.parity).1
    let cols := (armHigherPivotPeriods Q T.parity).2
    let r (i : Fin rows.length) := rows.getD i.val 0
    let c (i : Fin rows.length) := cols.getD i.val 0
    let A₀ := proxyLocalMatrix D M u x Q T.cell false c r
    let component := proxyRawProjectComponent D M u x Q T.cell c r T.period T.border
    armHigherProjectDigits D M u x Q false T =
      ⟨A₀.det ^ 2, ((component 0).1, (component 1).1),
        ((component 0).2, (component 1).2)⟩ := by
  let rows := (armHigherPivotPeriods Q T.parity).1
  let cols := (armHigherPivotPeriods Q T.parity).2
  let r (i : Fin rows.length) := rows.getD i.val 0
  let c (i : Fin rows.length) := cols.getD i.val 0
  have hget (ts : List ℕ) (i : Fin ts.length) : ts.get i = ts.getD i.val 0 :=
    (List.getD_eq_get ts 0 i).symm
  have hM₀ : (armHigherLocalPivot D M u x Q T.cell T.parity).leading.transpose =
      proxyLocalMatrix D M u x Q T.cell false c r := by
    dsimp only [armHigherLocalPivot]
    apply Matrix.ext
    intro i j
    change armHigherPivotEntry D M u x Q T.cell false (rows.get j) (cols.getD i.val 0) =
      armHigherPivotEntry D M u x Q T.cell false (cols.getD i.val 0) (rows.getD j.val 0)
    rw [hget]
    exact armHigherFoldEntry_symm D M u x Q T.cell false _ _
  have hM₁ : (armHigherLocalPivot D M u x Q T.cell T.parity).first.transpose =
      proxyLocalMatrix D M u x Q T.cell true c r := by
    dsimp only [armHigherLocalPivot]
    apply Matrix.ext
    intro i j
    change armHigherPivotEntry D M u x Q T.cell true (rows.get j) (cols.getD i.val 0) =
      armHigherPivotEntry D M u x Q T.cell true (cols.getD i.val 0) (rows.getD j.val 0)
    rw [hget]
    exact armHigherFoldEntry_symm D M u x Q T.cell true _ _
  dsimp only
  unfold armHigherProjectDigits
  dsimp only
  rw [hM₀, hM₁]
  simp only [armHigherLocalPivot, proxyRawProjectComponent,
    proxyNodeGamma, proxyNodeEntry, armHigherBorderDigit,
    ite_true, Bool.false_eq_true, ite_false, Bool.not_false, Bool.not_true,
    Bool.true_and, Bool.false_and, hget]
  norm_num only
  with_unfolding_all rfl
private theorem proxyProject_col_digits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (T : ArmHigherResidualType) :
    let rows := (armHigherPivotPeriods Q T.parity).1
    let cols := (armHigherPivotPeriods Q T.parity).2
    let r (i : Fin rows.length) := rows.getD i.val 0
    let c (i : Fin rows.length) := cols.getD i.val 0
    let L := proxyDualProjectedCol D M u x Q T.cell r c T.period T.border
    (armHigherProjectDigits D M u x Q false T).leading =
        (TrivSqZeroExt.fst (L 0), TrivSqZeroExt.fst (L 1)) ∧
      (armHigherProjectDigits D M u x Q false T).first =
        (TrivSqZeroExt.snd (L 0), TrivSqZeroExt.snd (L 1)) := by
  let rows := (armHigherPivotPeriods Q T.parity).1
  let cols := (armHigherPivotPeriods Q T.parity).2
  let r (i : Fin rows.length) := rows.getD i.val 0
  let c (i : Fin rows.length) := cols.getD i.val 0
  have h₀ := proxyDualProjectedRow_digits D M u x Q T.cell c r T.period T.border 0
  have h₁ := proxyDualProjectedRow_digits D M u x Q T.cell c r T.period T.border 1
  rw [proxyProject_col_raw]
  simp only [proxyDualProjectedCol_swap]
  constructor
  · exact Prod.ext (congrArg Prod.fst h₀).symm (congrArg Prod.fst h₁).symm
  · exact Prod.ext (congrArg Prod.snd h₀).symm (congrArg Prod.snd h₁).symm
/-- The same-label Schur displacement proves projective cancellation for
both digits. The border flags may differ; projected vectors need not agree. -/
private theorem proxyProject_same_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (b : Bool) (j : ℕ) (br bc : Bool) :
    let R : ArmHigherResidualType := ⟨I, b, j, br⟩
    let C : ArmHigherResidualType := ⟨I, b, j, bc⟩
    proxyWedge (armHigherProjectDigits D M u x Q true R).leading
        (armHigherProjectDigits D M u x Q false C).leading = 0 ∧
      proxyWedge (armHigherProjectDigits D M u x Q true R).leading
          (armHigherProjectDigits D M u x Q false C).first +
        proxyWedge (armHigherProjectDigits D M u x Q true R).first
          (armHigherProjectDigits D M u x Q false C).leading = 0 := by
  let rows := (armHigherPivotPeriods Q b).1
  let cols := (armHigherPivotPeriods Q b).2
  let r (i : Fin rows.length) := rows.getD i.val 0
  let c (i : Fin rows.length) := cols.getD i.val 0
  have hR := proxyProject_row_digits D M u x Q ⟨I, b, j, br⟩
  have hC := proxyProject_col_digits D M u x Q ⟨I, b, j, bc⟩
  have h := proxyDualWedge_coefficients
    (proxyDualProjectedRow D M u x Q I r c j br)
    (proxyDualProjectedCol D M u x Q I r c j bc)
    (proxyDualProjected_wedge D M u x Q I r c j br bc)
  dsimp only at hR hC ⊢
  rw [hR.1, hC.1, hR.2, hC.2]
  unfold proxyWedge
  convert h using 1 <;> with_unfolding_all rfl
private theorem proxyProject_same_parity_leading (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) {x : ℚ} (Q : ArmHigherPivotShape)
    (R C : ArmHigherResidualType) (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hr₀ : 0 ≤ armHigherCellMid R.cell) (hr₁ : armHigherCellMid R.cell < x)
    (hc₀ : 0 ≤ armHigherCellMid C.cell) (hc₁ : armHigherCellMid C.cell < x)
    (hp : R.parity = C.parity) (hj : R.period = C.period) :
    proxyWedge (armHigherProjectDigits D M u x Q true R).leading
      (armHigherProjectDigits D M u x Q false C).leading = 0 := by
  cases R with | mk I b j br =>
  cases C with | mk J b' j' bc =>
  dsimp only at hp hj hr₀ hr₁ hc₀ hc₁
  subst b'
  subst j'
  have hC := armHigherFoldProject_leading_congr D M u x Q false
    ⟨J, b, j, bc⟩ ⟨I, b, j, bc⟩ rfl rfl rfl
    (fun k derivative => proxyPrefix_leading D M u k derivative hSupport hx hc₀ hc₁ hr₀ hr₁)
  rw [hC]
  exact (proxyProject_same_cell D M u x Q I b j br bc).1

private theorem proxyProject_same_parity_sector (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) {x : ℚ} (Q : ArmHigherPivotShape)
    (R C : ArmHigherResidualType) (hu : u.Coprime 2)
    (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hr₀ : 0 ≤ armHigherCellMid R.cell) (hr₁ : armHigherCellMid R.cell < x)
    (hc₀ : 0 ≤ armHigherCellMid C.cell) (hc₁ : armHigherCellMid C.cell < x)
    (hp : R.parity = C.parity) (hj : R.period = C.period)
    (hsector : proxySector D M x R = proxySector D M x C) :
    proxyWedge (armHigherProjectDigits D M u x Q true R).leading
        (armHigherProjectDigits D M u x Q false C).leading = 0 ∧
      proxyWedge (armHigherProjectDigits D M u x Q true R).leading
          (armHigherProjectDigits D M u x Q false C).first +
        proxyWedge (armHigherProjectDigits D M u x Q true R).first
          (armHigherProjectDigits D M u x Q false C).leading = 0 := by
  cases R with | mk I b j br =>
  cases C with | mk J b' j' bc =>
  dsimp only at hp hj hr₀ hr₁ hc₀ hc₁
  subst b'
  subst j'
  have hC := armHigherFoldProject_congr D M u x Q false
    ⟨J, b, j, bc⟩ ⟨I, b, j, bc⟩ rfl rfl rfl
    (fun k first derivative => proxyPrefix_proxySector D M u
      ⟨J, b, j, bc⟩ ⟨I, b, j, br⟩ k first derivative hu hSupport hx
      hc₀ hc₁ hr₀ hr₁ hsector.symm)
  rw [hC]
  exact proxyProject_same_cell D M u x Q I b j br bc
private theorem proxyBase_noLow_lower (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sector : Bool) (T : ArmHigherResidualType) :
    2 ≤ proxySymBase rows Q half sector .noLow T := by
  simp only [proxySymBase]
  split_ifs <;> omega

private theorem proxyBase_halfLow_lower (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sector : Bool) (j : ℕ) (T : ArmHigherResidualType) :
    1 ≤ proxySymBase rows Q half sector (.halfLow j) T := by
  simp only [proxySymBase]
  split_ifs <;> omega

private theorem proxyBase_halfLow_other (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sector : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (h : T.period ≠ j) : proxySymBase rows Q half sector (.halfLow j) T = 3 := by
  simp [proxySymBase, h]

private theorem proxyBase_zeroLow_other (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sector chosen : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (h : T.period ≠ j) : proxySymBase rows Q half sector (.zeroLow j chosen) T = 4 := by
  simp [proxySymBase, h]

private theorem proxyBase_zeroLow_high (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (sector chosen : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (h : sector ≠ chosen) : 2 ≤ proxySymBase rows Q true sector (.zeroLow j chosen) T := by
  simp [proxySymBase, h]
  split_ifs <;> omega

private theorem proxyBase_different_periods (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sr ss : Bool) (mode : ArmHigherPivotProxyMode)
    (R S : ArmHigherResidualType) (hDiff : R.period ≠ S.period) :
    4 ≤ proxySymBase rows Q half sr mode R + proxySymBase rows Q half ss mode S := by
  cases mode with
  | noLow =>
    have hR := proxyBase_noLow_lower rows Q half sr R
    have hS := proxyBase_noLow_lower rows Q half ss S
    omega
  | halfLow j =>
    by_cases hR : R.period = j
    · have hS : S.period ≠ j := fun h => hDiff (hR.trans h.symm)
      rw [proxyBase_halfLow_other rows Q half ss j S hS]
      have h := proxyBase_halfLow_lower rows Q half sr j R
      omega
    · rw [proxyBase_halfLow_other rows Q half sr j R hR]
      have h := proxyBase_halfLow_lower rows Q half ss j S
      omega
  | zeroLow j chosen =>
    by_cases hR : R.period = j
    · have hS : S.period ≠ j := fun h => hDiff (hR.trans h.symm)
      rw [proxyBase_zeroLow_other rows Q half ss chosen j S hS]
      omega
    · rw [proxyBase_zeroLow_other rows Q half sr chosen j R hR]
      omega

private theorem proxyBase_different_sectors (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (sr ss : Bool) (mode : ArmHigherPivotProxyMode)
    (R S : ArmHigherResidualType) (hDiff : sr ≠ ss) :
    2 ≤ proxySymBase rows Q true sr mode R + proxySymBase rows Q true ss mode S := by
  cases mode with
  | noLow =>
    have h := proxyBase_noLow_lower rows Q true sr R
    omega
  | halfLow j =>
    have hR := proxyBase_halfLow_lower rows Q true sr j R
    have hS := proxyBase_halfLow_lower rows Q true ss j S
    omega
  | zeroLow j chosen =>
    by_cases hR : sr = chosen
    · have hS : ss ≠ chosen := fun h => hDiff (hR.trans h.symm)
      have h := proxyBase_zeroLow_high rows Q ss chosen j S hS
      omega
    · have h := proxyBase_zeroLow_high rows Q sr chosen j R hR
      omega
private theorem proxyCellRows_own_mem (rows : List ArmHigherResidualType)
    (R : ArmHigherResidualType) (hR : R ∈ rows) :
    R ∈ proxyCellRows rows R.cell R.parity := by
  simp [proxyCellRows, hR]

private theorem proxyCellRows_opposite_mem (rows : List ArmHigherResidualType)
    (R S : ArmHigherResidualType) (hS : S ∈ rows)
    (hcell : S.cell = R.cell) (hparity : S.parity = !R.parity) :
    S ∈ proxyCellRows rows R.cell (!R.parity) := by
  simp [proxyCellRows, hS, hcell, hparity]

private theorem proxy_orientation_sum (m n : ℕ) (b : Bool) :
    (if decide (m < n) || (m == n && !b) then 4 else 2) +
      (if decide (n < m) || (n == m && b) then 4 else 2) = 6 := by
  by_cases he : m = n
  · subst n
    cases b <;> simp
  · have hne : n ≠ m := fun h => he h.symm
    by_cases hlt : m < n
    · have hnl : ¬ n < m := by omega
      cases b <;> simp [he, hne, hlt, hnl]
    · have hnl : n < m := by omega
      cases b <;> simp [he, hne, hlt, hnl]

private theorem proxyBase_zeroLow_nonempty (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sector chosen : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (hOpp : (proxyCellRows rows T.cell (!T.parity)).isEmpty = false) :
    2 ≤ proxySymBase rows Q half sector (.zeroLow j chosen) T := by
  simp [proxySymBase, hOpp]
  split_ifs <;> omega

private theorem proxyBase_noLow_near (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sr ss : Bool) (R S : ArmHigherResidualType)
    (hR : R ∈ rows) (hS : S ∈ rows)
    (hcell : S.cell = R.cell) (hparity : S.parity = !R.parity) :
    (if proxyDegreeOne Q && R.period == 1 && S.period == 1 then 4 else 6) ≤
      proxySymBase rows Q half sr .noLow R + proxySymBase rows Q half ss .noLow S := by
  let o := proxyCellRows rows R.cell R.parity
  let p := proxyCellRows rows R.cell (!R.parity)
  have hO : proxyCellRows rows R.cell R.parity = o := rfl
  have hP : proxyCellRows rows R.cell (!R.parity) = p := rfl
  have hOwnS : proxyCellRows rows S.cell S.parity = p := by rw [hcell, hparity]
  have hOppS : proxyCellRows rows S.cell (!S.parity) = o := by
    rw [hcell, hparity, Bool.not_not]
  have hRm : R ∈ o := proxyCellRows_own_mem rows R hR
  have hSm : S ∈ p := proxyCellRows_opposite_mem rows R S hS hcell hparity
  have hAllSwap : (p ++ o).all (fun T => T.period == 1) =
      (o ++ p).all (fun T => T.period == 1) := by
    rw [List.all_append, List.all_append]
    exact Bool.and_comm _ _
  by_cases hPure : (proxyDegreeOne Q && (o ++ p).all (fun T => T.period == 1)) = true
  · obtain ⟨hD, hAll⟩ := Bool.and_eq_true_iff.mp hPure
    have hr : R.period = 1 := by
      have h := List.all_eq_true.mp hAll R (List.mem_append.mpr (Or.inl hRm))
      simpa using h
    have hs : S.period = 1 := by
      have h := List.all_eq_true.mp hAll S (List.mem_append.mpr (Or.inr hSm))
      simpa using h
    simp only [proxySymBase, hcell, hparity, Bool.not_not]
    rw [hAllSwap, if_pos hPure, if_pos hPure]
    simp [hD, hr, hs]
  · have hSum : proxySymBase rows Q half sr .noLow R +
        proxySymBase rows Q half ss .noLow S = 6 := by
      simp only [proxySymBase, hcell, hparity, Bool.not_not]
      rw [hAllSwap, if_neg hPure, if_neg hPure]
      exact proxy_orientation_sum o.length p.length R.parity
    rw [hSum]
    split_ifs <;> omega
private theorem proxyCellRows_near_members (rows : List ArmHigherResidualType)
    (R S : ArmHigherResidualType) (hR : R ∈ rows) (hS : S ∈ rows)
    (hcell : S.cell = R.cell) (hparity : S.parity = !R.parity) :
    R ∈ proxyCellRows rows R.cell R.parity ∧
      S ∈ proxyCellRows rows R.cell (!R.parity) ∧
      S ∈ proxyCellRows rows S.cell S.parity ∧
      R ∈ proxyCellRows rows S.cell (!S.parity) := by
  have hflip : R.parity = !S.parity := by rw [hparity, Bool.not_not]
  exact ⟨proxyCellRows_own_mem rows R hR,
    proxyCellRows_opposite_mem rows R S hS hcell hparity,
    proxyCellRows_own_mem rows S hS,
    proxyCellRows_opposite_mem rows S R hR hcell.symm hflip⟩

private theorem proxyBase_zeroLow_near (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sr ss chosen : Bool) (j : ℕ)
    (R S : ArmHigherResidualType) (hR : R ∈ rows) (hS : S ∈ rows)
    (hcell : S.cell = R.cell) (hparity : S.parity = !R.parity) :
    (if proxyDegreeOne Q && R.period == 1 && S.period == 1 then 4 else 6) ≤
      proxySymBase rows Q half sr (.zeroLow j chosen) R +
        proxySymBase rows Q half ss (.zeroLow j chosen) S := by
  obtain ⟨hRo, hSp, _, hRp⟩ := proxyCellRows_near_members rows R S hR hS hcell hparity
  have hPR : (proxyCellRows rows R.cell (!R.parity)).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨S, hSp⟩
  have hPS : (proxyCellRows rows S.cell (!S.parity)).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨R, hRp⟩
  by_cases hRj : R.period = j
  · by_cases hSj : S.period = j
    · have hPj : (proxyCellRows rows R.cell (!R.parity)).any (fun T => T.period == j) = true :=
        List.any_eq_true.mpr ⟨S, hSp, by simp [hSj]⟩
      have hOj : (proxyCellRows rows R.cell R.parity).any (fun T => T.period == j) = true :=
        List.any_eq_true.mpr ⟨R, hRo, by simp [hRj]⟩
      by_cases hj : j = 1
      · rcases hj with rfl
        cases hD : proxyDegreeOne Q <;>
          simp [proxySymBase, hcell, hparity, Bool.not_not, hRj, hSj, hPj, hOj, hD]
      · cases hD : proxyDegreeOne Q <;>
          simp [proxySymBase, hcell, hparity, Bool.not_not, hRj, hSj, hPj, hOj, hD, hj]
    · rw [proxyBase_zeroLow_other rows Q half ss chosen j S hSj]
      have h := proxyBase_zeroLow_nonempty rows Q half sr chosen j R hPR
      split_ifs <;> omega
  · rw [proxyBase_zeroLow_other rows Q half sr chosen j R hRj]
    have h := proxyBase_zeroLow_nonempty rows Q half ss chosen j S hPS
    split_ifs <;> omega

private theorem proxyBase_halfLow_near (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sr ss : Bool) (j : ℕ)
    (R S : ArmHigherResidualType) (hR : R ∈ rows) (hS : S ∈ rows)
    (hcell : S.cell = R.cell) (hparity : S.parity = !R.parity) :
    (if proxyDegreeOne Q && R.period == 1 && S.period == 1 then 4 else 6) ≤
      proxySymBase rows Q half sr (.halfLow j) R +
        proxySymBase rows Q half ss (.halfLow j) S := by
  obtain ⟨hRo, hSp, hSo, hRp⟩ := proxyCellRows_near_members rows R S hR hS hcell hparity
  have hRoLen := List.length_pos_of_mem hRo
  have hSpLen := List.length_pos_of_mem hSp
  have hSoLen := List.length_pos_of_mem hSo
  have hRpLen := List.length_pos_of_mem hRp
  have hLenR : (proxyCellRows rows R.cell R.parity).length +
      (proxyCellRows rows R.cell (!R.parity)).length ≠ 1 := by omega
  have hLenS : (proxyCellRows rows S.cell S.parity).length +
      (proxyCellRows rows S.cell (!S.parity)).length ≠ 1 := by omega
  have hLenSwap : (proxyCellRows rows R.cell (!R.parity)).length +
      (proxyCellRows rows R.cell R.parity).length ≠ 1 := by omega
  cases hD : proxyDegreeOne Q with
  | false =>
    have hvR : proxySymBase rows Q half sr (.halfLow j) R = 3 := by
      simp [proxySymBase, hD, hLenR]
    have hvS : proxySymBase rows Q half ss (.halfLow j) S = 3 := by
      simp [proxySymBase, hD, hLenS]
    rw [hvR, hvS]
    split_ifs <;> omega
  | true =>
    by_cases hj : j = 1
    · subst j
      by_cases hR₁ : R.period = 1
      · by_cases hS₁ : S.period = 1
        · have hP₁ : (proxyCellRows rows R.cell (!R.parity)).any (fun T => T.period == 1) = true :=
            List.any_eq_true.mpr ⟨S, hSp, by simp [hS₁]⟩
          have hO₁ : (proxyCellRows rows R.cell R.parity).any (fun T => T.period == 1) = true :=
            List.any_eq_true.mpr ⟨R, hRo, by simp [hR₁]⟩
          simp only [proxySymBase, hcell, hparity, Bool.not_not, hR₁, hS₁,
            hD, hP₁, hO₁]
          simp [hLenR, hLenSwap]
          split_ifs <;> omega
        · have hPN : (proxyCellRows rows R.cell (!R.parity)).any (fun T => T.period != 1) = true :=
            List.any_eq_true.mpr ⟨S, hSp, by simp [hS₁]⟩
          simp [proxySymBase, hD, hcell, hparity, Bool.not_not,
            hR₁, hS₁, hLenR, hLenSwap, hPN]
      · by_cases hS₁ : S.period = 1
        · have hON : (proxyCellRows rows R.cell R.parity).any (fun T => T.period != 1) = true :=
            List.any_eq_true.mpr ⟨R, hRo, by simp [hR₁]⟩
          simp [proxySymBase, hD, hcell, hparity, Bool.not_not,
            hR₁, hS₁, hLenR, hLenSwap, hON]
        · simp [proxySymBase, hD, hR₁, hS₁]
    · have hvR : proxySymBase rows Q half sr (.halfLow j) R = 3 := by
        simp [proxySymBase, hD, hj, hLenR]
      have hvS : proxySymBase rows Q half ss (.halfLow j) S = 3 := by
        simp [proxySymBase, hD, hj, hLenS]
      rw [hvR, hvS]
      split_ifs <;> omega
private def proxyResidualAt (M : TranslatedArmMode) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) (isRow : Bool) : List ArmHigherResidualType :=
  let g := armModeRankMove M 1
  let stop := g + 1 + 2 * armModeRankSuffix M
  let (pr, pc) := armHigherPivotPeriods Q b
  let own := if isRow then pr else pc
  let opposite := if isRow then pc else pr
  let w := (j : ℚ) * x + armHigherCellMid I
  let common := decide (g ≤ w ∧ w < g + 1)
  let suffix := decide (g + 1 ≤ w ∧ w < stop)
  let parity := armHigherRowParity j b
  let here := common || (suffix && parity == isRow)
  let there := common || (suffix && parity != isRow)
  (if here && !(own.contains j) then [⟨I, b, j, false⟩] else []) ++
    (if opposite.contains j && !there then [⟨I, b, j, true⟩] else [])

private def proxyTypesSide (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (isRow : Bool) : List ArmHigherResidualType :=
  let number := max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
    (Q.principalPeriods + Q.alternatingPeriods)
  (armHigherResidueCells D M u x).flatMap fun I => [false, true].flatMap fun b =>
    (List.range number).flatMap fun j => proxyResidualAt M x Q I b j isRow

private theorem proxyTypes_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) :
    armHigherPivotTypes D M u x Q =
      (proxyTypesSide D M u x Q true, proxyTypesSide D M u x Q false) := rfl

private theorem proxyResidualAt_flip (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) (side : Bool) :
    (proxyResidualAt M x Q I b j side).map proxyReflect =
      proxyResidualAt M x Q I (!b) j (!side) := by
  have hp : armHigherPivotPeriods Q true =
      ((armHigherPivotPeriods Q false).2, (armHigherPivotPeriods Q false).1) :=
    armHigherFoldPeriods_flip Q false
  have hr : armHigherRowParity j true = !(armHigherRowParity j false) :=
    armHigherFoldRowParity_flip j false
  cases b <;> cases side <;> cases hb : armHigherRowParity j false <;>
    simp only [proxyResidualAt, hp, hr, hb, Bool.not_false, Bool.not_true,
      Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, beq_true, beq_false,
      Bool.bne_true, Bool.bne_false, Bool.and_false, Bool.and_true, Bool.or_false,
      Bool.or_true, List.map_append]
  all_goals split_ifs <;> rfl

private theorem proxyTypesSide_reflect (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ proxyTypesSide D M u x Q side) :
    proxyReflect T ∈ proxyTypesSide D M u x Q (!side) := by
  unfold proxyTypesSide at hT ⊢
  obtain ⟨I, hI, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨b, hb, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨j, hj, hT⟩ := List.mem_flatMap.mp hT
  apply List.mem_flatMap.mpr
  refine ⟨I, hI, List.mem_flatMap.mpr ⟨!b, ?_, List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩⟩
  · cases b <;> simp
  · rw [← proxyResidualAt_flip]
    exact List.mem_map.mpr ⟨T, hT, rfl⟩

private theorem proxyResidualAt_cell (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) (side : Bool)
    (T : ArmHigherResidualType) (hT : T ∈ proxyResidualAt M x Q I b j side) : T.cell = I := by
  unfold proxyResidualAt at hT
  dsimp only at hT
  split_ifs at hT <;> simp_all only [List.mem_append, List.mem_singleton, List.not_mem_nil,
    or_false, false_or]
  all_goals rcases hT with rfl | rfl <;> rfl

private theorem proxyTypesSide_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ proxyTypesSide D M u x Q side) :
    T.cell ∈ armHigherResidueCells D M u x := by
  unfold proxyTypesSide at hT
  obtain ⟨I, hI, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨b, _, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨j, _, hT⟩ := List.mem_flatMap.mp hT
  exact (proxyResidualAt_cell M x Q I b j side T hT).symm ▸ hI

private theorem proxy_pivot_guard (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q ∈ armHigherPivots D M u x) :
    armHigherPolarGuard D M u x := by
  unfold armHigherPivots at hQ
  split at hQ
  · assumption
  · simp at hQ

private theorem proxy_pivot_main (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q ∈ armHigherPivots D M u x) :
    Q.alternatingPeriods = 0 ∨ Q.principalPeriods = ⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1 := by
  unfold armHigherPivots at hQ
  split at hQ
  · dsimp only at hQ
    rcases List.mem_append.mp hQ with hregular | hfolded
    · split at hregular
      · rcases List.mem_append.mp hregular with hprincipal | hextra
        · simp only [List.mem_singleton] at hprincipal
          subst Q
          exact Or.inl rfl
        · split at hextra
          · rcases List.mem_append.mp hextra with hdegree | halt
            · simp only [List.mem_singleton] at hdegree
              subst Q
              exact Or.inl rfl
            · split at halt
              · simp only [List.mem_singleton] at halt
                subst Q
                exact Or.inr rfl
              · simp only [List.not_mem_nil] at halt
          · simp only [List.not_mem_nil] at hextra
      · simp only [List.not_mem_nil] at hregular
    · split at hfolded
      · simp only [List.mem_singleton] at hfolded
        subst Q
        exact Or.inr rfl
      · simp only [List.not_mem_nil] at hfolded
  · simp only [List.not_mem_nil] at hQ
private theorem proxy_tail_outside (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q ∈ armHigherPivots D M u x)
    (hx : 0 < x) (j : ℕ)
    (hj : j ∈ (List.range Q.alternatingPeriods).map (Q.principalPeriods + ·)) :
    armModeRankMove M 1 + 1 < (j : ℚ) * x := by
  rcases proxy_pivot_main D M u x Q hQ with hzero | hmain
  · simp [hzero] at hj
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    have hN : ⌊(armModeRankMove M 1 + 1) / x⌋₊ + 1 ≤ Q.principalPeriods + k := by omega
    have hJ : (⌊(armModeRankMove M 1 + 1) / x⌋₊ : ℚ) + 1 ≤
        ((Q.principalPeriods + k : ℕ) : ℚ) := by exact_mod_cast hN
    exact (div_lt_iff₀ hx).mp ((Nat.lt_floor_add_one _).trans_le hJ)

private theorem proxyRow_here_not_opposite (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x) (hx : 0 < x) (r : ℚ) (hr : 0 ≤ r)
    (b : Bool) (j : ℕ)
    (hHere : (armModeRankMove M 1 ≤ (j : ℚ) * x + r ∧
        (j : ℚ) * x + r < armModeRankMove M 1 + 1) ∨
      (armModeRankMove M 1 + 1 ≤ (j : ℚ) * x + r ∧
        (j : ℚ) * x + r < armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) ∧
        armHigherRowParity j b = true)
    (hOwn : j ∉ (armHigherPivotPeriods Q b).1) :
    j ∉ (armHigherPivotPeriods Q b).2 := by
  intro hCol
  change j ∈ List.range Q.principalPeriods ++
    ((List.range Q.alternatingPeriods).map (Q.principalPeriods + ·)).filter
      (fun k => !(armHigherRowParity k b)) at hCol
  rcases List.mem_append.mp hCol with hmain | htail
  · apply hOwn
    exact List.mem_append.mpr (Or.inl hmain)
  · obtain ⟨hj, hp⟩ := List.mem_filter.mp htail
    have hparity : armHigherRowParity j b = false := by simpa using hp
    have hout := proxy_tail_outside D M u x Q hQ hx j hj
    rcases hHere with hcommon | hsuffix
    · linarith only [hout, hr, hcommon.2]
    · simp only [hparity, Bool.false_eq_true, and_false] at hsuffix

private theorem proxyResidualAt_labels (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) (side : Bool)
    (T : ArmHigherResidualType) (hT : T ∈ proxyResidualAt M x Q I b j side) :
    T.parity = b ∧ T.period = j := by
  unfold proxyResidualAt at hT
  dsimp only at hT
  split_ifs at hT <;> simp_all only [List.mem_append, List.mem_singleton, List.not_mem_nil,
    or_false, false_or]
  all_goals rcases hT with rfl | rfl <;> simp

/-- The border status of an actual residual row is fixed by the opposite
pivot list. Tail periods cannot masquerade as common-strip physical nodes. -/
private theorem proxyResidualAt_row_border (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x) (hx : 0 < x)
    (I : ArmHigherResidueCell) (hI : I ∈ armHigherResidueCells D M u x)
    (b : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (hT : T ∈ proxyResidualAt M x Q I b j true) :
    T.border = (armHigherPivotPeriods Q b).2.contains j := by
  have hr := (proxy_mid_bounds D M u hx hI).1
  unfold proxyResidualAt at hT
  dsimp only at hT
  simp only [Bool.true_eq, ite_true] at hT
  rcases List.mem_append.mp hT with hPhysical | hBorder
  · split at hPhysical
    · rename_i hcond
      simp only [List.mem_singleton] at hPhysical
      subst T
      obtain ⟨hHereBool, hOwnBool⟩ := Bool.and_eq_true_iff.mp hcond
      have hOwn : j ∉ (armHigherPivotPeriods Q b).1 := by simpa using hOwnBool
      have hHere : (armModeRankMove M 1 ≤ (j : ℚ) * x + armHigherCellMid I ∧
          (j : ℚ) * x + armHigherCellMid I < armModeRankMove M 1 + 1) ∨
        (armModeRankMove M 1 + 1 ≤ (j : ℚ) * x + armHigherCellMid I ∧
          (j : ℚ) * x + armHigherCellMid I < armModeRankMove M 1 + 1 +
            2 * armModeRankSuffix M) ∧ armHigherRowParity j b = true := by
        simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_true] using hHereBool
      have hNo := proxyRow_here_not_opposite D M u x Q hQ hx (armHigherCellMid I) hr b j hHere hOwn
      have hBool : (armHigherPivotPeriods Q b).2.contains j = false := by simpa using hNo
      exact hBool.symm
    · simp at hPhysical
  · split at hBorder
    · rename_i hcond
      simp only [List.mem_singleton] at hBorder
      subst T
      exact (Bool.and_eq_true_iff.mp hcond).1.symm
    · simp at hBorder

private theorem proxyTypesSide_row_border (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x) (hx : 0 < x) (T : ArmHigherResidualType)
    (hT : T ∈ proxyTypesSide D M u x Q true) :
    T.border = (armHigherPivotPeriods Q T.parity).2.contains T.period := by
  unfold proxyTypesSide at hT
  obtain ⟨I, hI, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨b, _, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨j, _, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨hb, hj⟩ := proxyResidualAt_labels M x Q I b j true T hT
  rw [hb, hj]
  exact proxyResidualAt_row_border D M u x Q hQ hx I hI b j T hT
private theorem proxyTypes_col_reflect (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (C : ArmHigherResidualType)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2) :
    proxyReflect C ∈ (armHigherPivotTypes D M u x Q).1 := by
  change C ∈ proxyTypesSide D M u x Q false at hC
  change proxyReflect C ∈ proxyTypesSide D M u x Q true
  simpa only [Bool.not_false] using proxyTypesSide_reflect D M u x Q false C hC

private theorem proxyTypes_row_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x Q).1) : R.cell ∈ armHigherResidueCells D M u x :=
  proxyTypesSide_cell D M u x Q true R hR

private theorem proxyTypes_col_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (C : ArmHigherResidualType)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2) : C.cell ∈ armHigherResidueCells D M u x :=
  proxyTypesSide_cell D M u x Q false C hC

private theorem proxyTypes_pair_border (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q ∈ armHigherPivots D M u x)
    (hx : 0 < x) (R C : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x Q).1)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2)
    (hp : R.parity = !C.parity) (hj : R.period = C.period) : R.border = C.border := by
  have hS := proxyTypes_col_reflect D M u x Q C hC
  have hr := proxyTypesSide_row_border D M u x Q hQ hx R hR
  have hc := proxyTypesSide_row_border D M u x Q hQ hx (proxyReflect C) hS
  dsimp only [proxyReflect] at hc
  rw [hp, hj] at hr
  exact hr.trans hc.symm

/-- Every actual same-period pair has vanishing leading wedge, and within
one true sector its first mixed wedge also vanishes. -/
private theorem proxyProject_actual_same_period (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hu : u ∈ lownerArmUnits D.shifts) (hQ : Q ∈ armHigherPivots D M u x)
    (hA : armHigherPivotAdmitted D M u x Q) (R C : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x Q).1)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2) (hj : R.period = C.period) :
    proxyWedge (armHigherProjectDigits D M u x Q true R).leading
        (armHigherProjectDigits D M u x Q false C).leading = 0 ∧
      (proxySector D M x R = proxySector D M x C →
        proxyWedge (armHigherProjectDigits D M u x Q true R).leading
            (armHigherProjectDigits D M u x Q false C).first +
          proxyWedge (armHigherProjectDigits D M u x Q true R).first
            (armHigherProjectDigits D M u x Q false C).leading = 0) := by
  have hGuard := proxy_pivot_guard D M u x Q hQ
  have hSupport := hGuard.1
  have hx := hGuard.2.2.1
  have hUnit := proxy_unit_two D u hu
  have hRi := proxyTypes_row_cell D M u x Q R hR
  have hCi := proxyTypes_col_cell D M u x Q C hC
  obtain ⟨hr₀, hr₁⟩ := proxy_mid_bounds D M u hx hRi
  obtain ⟨hc₀, hc₁⟩ := proxy_mid_bounds D M u hx hCi
  by_cases hp : R.parity = C.parity
  · refine ⟨proxyProject_same_parity_leading D M u Q R C hSupport hx hr₀ hr₁ hc₀ hc₁ hp hj, ?_⟩
    intro hsector
    exact (proxyProject_same_parity_sector D M u Q R C hUnit hSupport hx
      hr₀ hr₁ hc₀ hc₁ hp hj hsector).2
  · have hOpp : R.parity = !C.parity := by
      cases hrp : R.parity <;> cases hcp : C.parity <;> simp_all
    have hb := proxyTypes_pair_border D M u x Q hQ hx R C hR hC hOpp hj
    have hSquare : (armHigherPivotPeriods Q C.parity).2.length =
        (armHigherPivotPeriods Q C.parity).1.length := (hA C.cell hCi C.parity).1
    have hLeading := proxyProject_opposite_leading D M u Q R C hSupport hx hRi hCi
      hSquare hOpp hj hb
    constructor
    · rw [hLeading]
      exact proxy_pair_wedge _
    · intro hsector
      have heq := proxyProject_opposite_sector D M u Q R C hUnit hSupport hx hRi hCi
        hSquare hOpp hj hb hsector
      rw [heq]
      exact proxy_mixed_pair_wedge _ _

private theorem proxyWeight_actual_same_period (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hu : u ∈ lownerArmUnits D.shifts) (hQ : Q ∈ armHigherPivots D M u x)
    (hA : armHigherPivotAdmitted D M u x Q) (R C : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x Q).1)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2) (hj : R.period = C.period)
    (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity)) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D - 1 ∧
      (proxySector D M x R = proxySector D M x C →
        armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D - 2) := by
  obtain ⟨hL, hF⟩ := proxyProject_actual_same_period D M u x Q hu hQ hA R C hR hC hj
  exact ⟨proxyWeight_far_leading D M u x Q R C hOff hL,
    fun hs => proxyWeight_far_digits D M u x Q R C hOff hL (hF hs)⟩
private theorem proxy_degree_shape (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q ∈ armHigherPivots D M u x)
    (hD : proxyDegreeOne Q = true) :
    Q = ⟨.degreeOne, 2, 0, 1⟩ ∧ armHigherOrder D = 2 := by
  unfold armHigherPivots at hQ
  split at hQ
  · dsimp only at hQ
    rcases List.mem_append.mp hQ with hregular | hfolded
    · split at hregular
      · rcases List.mem_append.mp hregular with hprincipal | hextra
        · simp only [List.mem_singleton] at hprincipal
          subst Q
          simp [proxyDegreeOne] at hD
        · split at hextra
          · rename_i hH
            rcases List.mem_append.mp hextra with hdegree | halt
            · simp only [List.mem_singleton] at hdegree
              subst Q
              exact ⟨rfl, hH⟩
            · split at halt
              · simp only [List.mem_singleton] at halt
                subst Q
                simp [proxyDegreeOne] at hD
              · simp only [List.not_mem_nil] at halt
          · simp only [List.not_mem_nil] at hextra
      · simp only [List.not_mem_nil] at hregular
    · split at hfolded
      · simp only [List.mem_singleton] at hfolded
        subst Q
        simp [proxyDegreeOne] at hD
      · simp only [List.not_mem_nil] at hfolded
  · simp only [List.not_mem_nil] at hQ

private theorem proxy_degree_schur (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (R C : ArmHigherResidualType)
    (hSupport : armHigherStructuredSupport D) (hx : 0 < x)
    (hr₀ : 0 ≤ armHigherCellMid R.cell) (hr₁ : armHigherCellMid R.cell < x)
    (hRb : R.border = true) (hCb : C.border = true)
    (hRj : R.period = 1) (hCj : C.period = 1) :
    armHigherLeadingSchur D M u x ⟨.degreeOne, 2, 0, 1⟩ R C = 0 := by
  let Q : ArmHigherPivotShape := ⟨.degreeOne, 2, 0, 1⟩
  let B := armHigherLocalPivot D M u x Q R.cell R.parity
  let A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) := fun i j =>
    armHigherPivotEntry D M u x Q R.cell false i.val j.val
  have hB : B.leading = A := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hzero := degreeOne_prefix_zero D M u x (armHigherCellMid R.cell) true hSupport hx hr₀ hr₁
  have h00 : A 0 0 = 0 := by
    simp [A, Q, armHigherPivotEntry, hzero]
  have hLeft : (fun i : Fin 2 => armHigherBorderDigit D M u x Q R
      (B.cols.getD i.val 0) false) = ![0, 1] := by
    funext i
    fin_cases i <;>
      simp [armHigherBorderDigit, hRb, hRj, B, Q, armHigherLocalPivot, armHigherPivotPeriods]
  have hRight : (fun i : Fin 2 => armHigherBorderDigit D M u x Q C
      (B.rows.get i) false) = ![0, 1] := by
    change (fun i : Fin 2 => armHigherBorderDigit D M u x Q C
      ((List.range 2).get i) false) = ![0, 1]
    have hget (i : Fin 2) : (List.range 2).get i = i.val := by
      exact List.getElem_range (by simpa using i.isLt)
    simp only [hget]
    funext i
    fin_cases i <;> simp [armHigherBorderDigit, hCb, hCj]
  unfold armHigherLeadingSchur
  dsimp only
  rw [hRb, hCb]
  dsimp only
  simp only [mul_zero, zero_sub]
  rw [hB]
  change -((fun i : Fin 2 => armHigherBorderDigit D M u x Q R
    (B.cols.getD i.val 0) false) ⬝ᵥ (A.adjugate *ᵥ
      fun i : Fin 2 => armHigherBorderDigit D M u x Q C (B.rows.get i) false)) = 0
  rw [hLeft, hRight, Matrix.adjugate_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00]
private theorem proxyWeight_actual_degree (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x) (hD : proxyDegreeOne Q = true)
    (R C : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x Q).1)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2)
    (hRj : R.period = 1) (hCj : C.period = 1) :
    armHigherPivotWeight D M u x Q R C ≤ armHigherOrder D := by
  obtain ⟨rfl, hH⟩ := proxy_degree_shape D M u x Q hQ hD
  have hGuard := proxy_pivot_guard D M u x ⟨.degreeOne, 2, 0, 1⟩ hQ
  have hx := hGuard.2.2.1
  have hRi := proxyTypes_row_cell D M u x ⟨.degreeOne, 2, 0, 1⟩ R hR
  obtain ⟨hr₀, hr₁⟩ := proxy_mid_bounds D M u hx hRi
  have hr := proxyTypesSide_row_border D M u x ⟨.degreeOne, 2, 0, 1⟩ hQ hx R hR
  have hc := proxyTypesSide_row_border D M u x ⟨.degreeOne, 2, 0, 1⟩ hQ hx
    (proxyReflect C) (proxyTypes_col_reflect D M u x ⟨.degreeOne, 2, 0, 1⟩ C hC)
  have hRb : R.border = true := by simpa [armHigherPivotPeriods, hRj] using hr
  have hCb : C.border = true := by simpa [proxyReflect, armHigherPivotPeriods, hCj] using hc
  have hz := proxy_degree_schur D M u x R C hGuard.1 hx hr₀ hr₁ hRb hCb hRj hCj
  have hw := armHigherFoldWeight_schur D M u x ⟨.degreeOne, 2, 0, 1⟩ R C hH hz
  simpa only [hH] using hw

private theorem proxyBase_near (rows : List ArmHigherResidualType)
    (Q : ArmHigherPivotShape) (half sr ss : Bool) (mode : ArmHigherPivotProxyMode)
    (R S : ArmHigherResidualType) (hR : R ∈ rows) (hS : S ∈ rows)
    (hcell : S.cell = R.cell) (hparity : S.parity = !R.parity) :
    (if proxyDegreeOne Q && R.period == 1 && S.period == 1 then 4 else 6) ≤
      proxySymBase rows Q half sr mode R + proxySymBase rows Q half ss mode S := by
  cases mode with
  | noLow => exact proxyBase_noLow_near rows Q half sr ss R S hR hS hcell hparity
  | halfLow j => exact proxyBase_halfLow_near rows Q half sr ss j R S hR hS hcell hparity
  | zeroLow j chosen => exact proxyBase_zeroLow_near rows Q half sr ss chosen j R S hR hS hcell hparity

private theorem proxy_double_cover (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hu : u ∈ lownerArmUnits D.shifts) (hQ : Q ∈ armHigherPivots D M u x)
    (hA : armHigherPivotAdmitted D M u x Q) (mode : ArmHigherPivotProxyMode)
    (R C : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x Q).1)
    (hC : C ∈ (armHigherPivotTypes D M u x Q).2) :
    2 * armHigherPivotWeight D M u x Q R C ≤
      armHigherPivotProxySym D M u x Q mode R +
        armHigherPivotProxySym D M u x Q mode (proxyReflect C) := by
  let rows := (armHigherPivotTypes D M u x Q).1
  let S := proxyReflect C
  let shift := if armHigherOrder D = 3 then 1 else 0
  have hSupport := (proxy_pivot_guard D M u x Q hQ).1
  have hH : armHigherOrder D = 2 + shift := by
    rcases hSupport.1 with h | h <;> simp [shift, h]
  have hS : S ∈ rows := proxyTypes_col_reflect D M u x Q C hC
  change 2 * armHigherPivotWeight D M u x Q R C ≤
    (proxySymBase rows Q (proxyHasHalf D) (proxySector D M x R) mode R + shift) +
      (proxySymBase rows Q (proxyHasHalf D) (proxySector D M x S) mode S + shift)
  by_cases hNear : R.cell = C.cell ∧ R.parity = C.parity
  · have hcell : S.cell = R.cell := hNear.1.symm
    have hparity : S.parity = !R.parity := by
      dsimp only [S, proxyReflect]
      rw [hNear.2]
    have hb := proxyBase_near rows Q (proxyHasHalf D) (proxySector D M x R)
      (proxySector D M x S) mode R S hR hS hcell hparity
    by_cases he : (proxyDegreeOne Q && R.period == 1 && S.period == 1) = true
    · have he' : proxyDegreeOne Q = true ∧ R.period = 1 ∧ C.period = 1 := by
        simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc, S, proxyReflect] using he
      have hw := proxyWeight_actual_degree D M u x Q hQ he'.1 R C hR hC he'.2.1 he'.2.2
      rw [if_pos he] at hb
      omega
    · have hw := proxyWeight_le_order D M u x Q R C
      rw [if_neg he] at hb
      omega
  · by_cases hj : R.period = C.period
    · have hw := proxyWeight_actual_same_period D M u x Q hu hQ hA R C hR hC hj hNear
      cases hHalf : proxyHasHalf D with
      | false =>
        have hs : proxySector D M x R = proxySector D M x C := by
          simp only [proxySector, hHalf, Bool.false_and]
        have h := hw.2 hs
        omega
      | true =>
        by_cases hs : proxySector D M x R = proxySector D M x S
        · have hs' : proxySector D M x R = proxySector D M x C := hs
          have h := hw.2 hs'
          omega
        · have hb := proxyBase_different_sectors rows Q (proxySector D M x R)
            (proxySector D M x S) mode R S hs
          omega
    · have hj' : R.period ≠ S.period := hj
      have hb := proxyBase_different_periods rows Q (proxyHasHalf D)
        (proxySector D M x R) (proxySector D M x S) mode R S hj'
      have hw := proxyWeight_far D M u x Q R C hNear
      omega

/-- Every explicit reference vector is feasible against the committed
projected-digit weight, on exactly the translated-type constructor domain. -/
theorem armHigherPivotProxy_feasible (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (u : ℕ)
    (hu : u ∈ lownerArmUnits D.shifts) (x : ℚ) (Q : ArmHigherPivotShape)
    (hQ : Q ∈ armHigherPivots D M u x)
    (hA : armHigherPivotAdmitted D M u x Q) :
    ∀ v ∈ armHigherPivotProxy D M u x Q,
      armHigherFeasible D M u x Q v.1 v.2 := by
  intro v hv
  obtain ⟨mode, _, rfl⟩ := List.mem_map.mp hv
  have hSupport := (proxy_pivot_guard D M u x Q hQ).1
  have hH : 2 ≤ armHigherOrder D := by rcases hSupport.1 with h | h <;> omega
  apply proxyVector_feasible_of_double_cover D M u x Q mode hH
  intro R hR C hC
  exact proxy_double_cover D M u x Q hu hQ hA mode R C hR hC

#print axioms armHigherPivotProxy_feasible
end CatalanCore.Uniform.Content.Generic.UR


