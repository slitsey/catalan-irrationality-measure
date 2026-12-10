module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAmbientCross
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedTransport
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherBordered
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Matrix

/-- Complete residue blocks contribute only the selected residue to a
same-residue leading Schur numerator. -/
theorem armHigherLeadingSchur_residue_model {K : Type*} [Field K]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {m : ℕ}
    (B : ρ → Matrix (Fin m) (Fin m) K) (hB : ∀ r, IsUnit (B r).det)
    (ω : ρ) (l r : Fin m → K) (e : K) :
    let left : Fin m × ρ → K := fun a => if a.2=ω then l a.1 else 0
    let right : Fin m × ρ → K := fun a => if a.2=ω then r a.1 else 0
    (B ω).det * (e - left ⬝ᵥ ((Matrix.blockDiagonal B)⁻¹ *ᵥ right)) =
      (B ω).det*e - l ⬝ᵥ ((B ω).adjugate *ᵥ r) := by
  classical
  dsimp only
  have hinv : (Matrix.blockDiagonal B)⁻¹ = Matrix.blockDiagonal (fun r => (B r)⁻¹) :=
    Matrix.inv_eq_left_inv (edgeFarBlockInverse_left B hB)
  rw [hinv]
  have hcontract :
      (fun a : Fin m × ρ => if a.2=ω then l a.1 else 0) ⬝ᵥ
        (Matrix.blockDiagonal (fun r => (B r)⁻¹) *ᵥ
          (fun a => if a.2=ω then r a.1 else 0)) = l ⬝ᵥ ((B ω)⁻¹ *ᵥ r) := by
    simp [dotProduct,Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  rw [hcontract]
  have hd : (B ω).det ≠ 0 := (hB ω).ne_zero
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  field_simp [hd]
  <;> ring

#print axioms armHigherLeadingSchur_residue_model

/-- Entrywise raw leading congruences transport a native Schur entry to
its one-residue adjugate numerator. No projected comparison is assumed. -/
theorem armHigherLeadingSchur_residue_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {m N : ℕ} (er ec : Fin N ≃ Fin m × ρ)
    (A : Matrix (Fin N) (Fin N) K) (B : ρ → Matrix (Fin m) (Fin m) K)
    (ω : ρ) (l r : Fin m → K) (left right : Fin N → K) (e e₀ : K)
    (hA : ∀ i j, 0 ≤ v (A i j)) (hUnit : v A.det=0)
    (hB : ∀ a i j, 0 ≤ v (B a i j)) (hUnits : ∀ a, v (B a).det=0)
    (hl : ∀ i, 0 ≤ v (l i)) (hr : ∀ i, 0 ≤ v (r i))
    (hRight : ∀ i, 0 ≤ v (right i))
    (hCompareB : ∀ i j, (1 : WithTop ℤ) ≤ v
      (A i j - Matrix.blockDiagonal B (er i) (ec j)))
    (hCompareR : ∀ i, (1 : WithTop ℤ) ≤ v
      (right i - if (er i).2=ω then r (er i).1 else 0))
    (hCompareL : ∀ i, (1 : WithTop ℤ) ≤ v
      (left i - if (ec i).2=ω then l (ec i).1 else 0))
    (hCompareE : (1 : WithTop ℤ) ≤ v (e-e₀)) :
    (1 : WithTop ℤ) ≤ v
      ((B ω).det * (e - left ⬝ᵥ (A⁻¹ *ᵥ right)) -
        ((B ω).det*e₀ - l ⬝ᵥ ((B ω).adjugate *ᵥ r))) := by
  classical
  let BD := Matrix.blockDiagonal B
  let A₀ := BD.submatrix er ec
  let l₀ : Fin m × ρ → K := fun a => if a.2=ω then l a.1 else 0
  let r₀ : Fin m × ρ → K := fun a => if a.2=ω then r a.1 else 0
  have hBD : ∀ i j, 0 ≤ v (BD i j) := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    dsimp only [BD]
    rw [Matrix.blockDiagonal_apply]
    split_ifs
    · exact hB _ _ _
    · simp
  have hBDUnit : v BD.det=0 := by
    apply armHigherFoldMatrix_blocks_unit v BD B hBD hB _ hUnits
    intro i j
    simp only [BD,sub_self,AddValuation.map_zero,le_top]
  have hA₀ : ∀ i j, 0 ≤ v (A₀ i j) := fun i j => hBD _ _
  have hA₀Unit : v A₀.det=0 := (det_reindex_val BD er ec).trans hBDUnit
  have hne (a : K) (ha : v a=0) : a ≠ 0 := by
    intro h; rw [h,AddValuation.map_zero] at ha; exact WithTop.top_ne_coe ha
  have hBUnits : ∀ a, IsUnit (B a).det := fun a => isUnit_iff_ne_zero.mpr (hne _ (hUnits a))
  have h := armHigherSchur_congr v A A₀
    (fun i (_ : Fin 1) => right i) (fun i (_ : Fin 1) => r₀ (er i))
    (fun (_ : Fin 1) i => left i) (fun (_ : Fin 1) i => l₀ (ec i))
    (fun (_ _ : Fin 1) => e) (fun (_ _ : Fin 1) => e₀) 1
    (isUnit_iff_ne_zero.mpr (hne _ hUnit))
    (isUnit_iff_ne_zero.mpr (hne _ hA₀Unit))
    (armHigherBorderedInverse_integral v A hA hUnit)
    (armHigherBorderedInverse_integral v A₀ hA₀ hA₀Unit)
    (fun i _ => hRight i) (by intro i j; dsimp only [r₀]; split_ifs; exact hr _; simp)
    (by intro i j; dsimp only [l₀]; split_ifs; exact hl _; simp)
    hCompareB (fun i _ => hCompareR i) (fun _ j => hCompareL j)
    (fun _ _ => hCompareE) (0 : Fin 1) (0 : Fin 1)
  have hform :
      (fun i => l₀ (ec i)) ⬝ᵥ (A₀⁻¹ *ᵥ fun i => r₀ (er i)) =
        l₀ ⬝ᵥ (BD⁻¹ *ᵥ r₀) := by
    rw [show A₀=BD.submatrix er ec from rfl,Matrix.inv_submatrix_equiv]
    simp only [Matrix.submatrix_mulVec_equiv,Function.comp_def,Equiv.apply_symm_apply]
    exact (ec.sum_comp (fun a => l₀ a * (BD⁻¹ *ᵥ r₀) a))
  have hlocal := armHigherLeadingSchur_residue_model B hBUnits ω l r e₀
  change (B ω).det*(e₀-l₀ ⬝ᵥ (BD⁻¹ *ᵥ r₀)) = _ at hlocal
  have hs : (1 : WithTop ℤ) ≤ v
      ((e-left ⬝ᵥ (A⁻¹ *ᵥ right))-(e₀-l₀ ⬝ᵥ (BD⁻¹ *ᵥ r₀))) := by
    change (1 : WithTop ℤ) ≤ v
      ((e-(Matrix.of (fun (_ : Fin 1) i => left i)*A⁻¹*Matrix.of (fun i (_ : Fin 1) => right i)) 0 0)-
        (e₀-(Matrix.of (fun (_ : Fin 1) i => l₀ (ec i))*A₀⁻¹*Matrix.of (fun i (_ : Fin 1) => r₀ (er i))) 0 0)) at h
    rw [Matrix.mul_assoc,Matrix.mul_assoc] at h
    change (1 : WithTop ℤ) ≤ v
      ((e-left ⬝ᵥ (A⁻¹ *ᵥ right))-
        (e₀-(fun i => l₀ (ec i)) ⬝ᵥ (A₀⁻¹ *ᵥ fun i => r₀ (er i)))) at h
    rwa [hform] at h
  rw [← hlocal,← mul_sub,AddValuation.map_mul,hUnits,zero_add]
  exact hs

#print axioms armHigherLeadingSchur_residue_congr

private theorem leadingSchur_type_fields (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ if side then (armHigherPivotTypes D M u x Q).1
      else (armHigherPivotTypes D M u x Q).2) :
    T.cell ∈ armHigherResidueCells D M u x ∧
      T.period < armHigherPivotTypeRange D M x Q := by
  cases side <;>
    simp only [armHigherPivotTypes,Bool.false_eq_true,ite_false,ite_true] at hT
  all_goals
    obtain ⟨I,hI,hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨b,_,hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨j,hj,hT⟩ := List.mem_flatMap.mp hT
    have hf := pivotCount_two_roles_mem I b j _ _ T hT
    exact ⟨hf.1 ▸ hI,hf.2.2 ▸ List.mem_range.mp hj⟩

/-- All metadata in the near packet comes from the existing typed label
classifier and its bounded period range. -/
theorem armHigherLeadingSchur_metadata (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (a : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.length)
    (b : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.length)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (ha : armHigherBorderedRowType D M n deleted p Q i=some a)
    (hb : armHigherBorderedColType D M n deleted p Q j=some b)
    (hn : 0<n) (hRange : armHigherPivotTypeRange D M ((p:ℚ)/n) Q ≤ p) :
    let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
    let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
    wr%p=wc%p →
      (R.cell=C.cell ∧ R.parity=C.parity) ∧ wr/p=R.period ∧ wc/p=C.period ∧
        ((wc:ℤ)-(wr:ℤ)).natAbs < p^2 := by
  dsimp only
  intro hmod
  have hp : 0<p := (Fact.out : p.Prime).pos
  let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
  let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
  let lr := (armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)
  let lc := (armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)
  have ha' : armHigherBorderedTypeIndex D M n deleted p Q true lr=some a := ha
  have hb' : armHigherBorderedTypeIndex D M n deleted p Q false lc=some b := hb
  have hR := leadingSchur_type_fields D M (p%armConductor D) ((p:ℚ)/n) Q true R (List.get_mem ..)
  have hC := leadingSchur_type_fields D M (p%armConductor D) ((p:ℚ)/n) Q false C (List.get_mem ..)
  have hr := armHigherBorderedType_period D M n deleted p Q true lr a ha' hp
  have hc := armHigherBorderedType_period D M n deleted p Q false lc b hb' hp
  have hsame := armHigherTypeLabels_same_residue D M n p (p%armConductor D) R C lr.1 lc.1
    hn hp hR.1 hC.1 (armHigherBorderedTypeIndex_spec D M n deleted p Q true lr a ha').2
    (armHigherBorderedTypeIndex_spec D M n deleted p Q false lc b hb').2 hmod
  refine ⟨hsame,hr,hc,?_⟩
  have hwr : lr.1 < p*p := (Nat.div_lt_iff_lt_mul hp).mp
    (hr.trans_lt (hR.2.trans_le hRange))
  have hwc : lc.1 < p*p := (Nat.div_lt_iff_lt_mul hp).mp
    (hc.trans_lt (hC.2.trans_le hRange))
  change ((lc.1:ℤ)-(lr.1:ℤ)).natAbs < p^2
  rw [pow_two]
  omega

#print axioms armHigherLeadingSchur_metadata

private theorem leadingSchur_eval {K : Type*} [CommRing K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType) (ev : Polynomial ℚ →+* K) :
    let B := armHigherLocalPivot D M u x Q R.cell R.parity
    let l := fun i : Fin B.rows.length => ev (armHigherBorderDigit D M u x Q R (B.cols.getD i.val 0) false)
    let r := fun i : Fin B.rows.length => ev (armHigherBorderDigit D M u x Q C (B.rows.get i) false)
    let e := match R.border,C.border with
      | false,false => ev (armHigherPivotEntry D M u x Q R.cell false R.period C.period)
      | true,true => 0
      | _,_ => if R.period=C.period then 1 else 0
    ev (armHigherLeadingSchur D M u x Q R C) =
      (B.leading.map ev).det*e-l ⬝ᵥ ((B.leading.map ev).adjugate *ᵥ r) := by
  dsimp only
  have hAdj : ((armHigherLocalPivot D M u x Q R.cell R.parity).leading.adjugate.map ev) =
      ((armHigherLocalPivot D M u x Q R.cell R.parity).leading.map ev).adjugate :=
    ev.map_adjugate _
  simp only [armHigherLeadingSchur,map_sub,map_mul,RingHom.map_dotProduct,
    RingHom.map_mulVec,RingHom.map_det,Function.comp_def,hAdj]
  congr 1
  cases R.border <;> cases C.border <;> simp

#print axioms leadingSchur_eval

/-- The raw residue-block congruence gives exactly the formula's leading
Schur numerator after clearing its local determinant. -/
theorem armHigherLeadingSchur_local_congr {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (ev : Polynomial ℚ →+* K) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {N : ℕ}
    (er ec : Fin N ≃ Fin (armHigherLocalPivot D M u x Q R.cell R.parity).rows.length × ρ)
    (A : Matrix (Fin N) (Fin N) K)
    (B : ρ → Matrix (Fin (armHigherLocalPivot D M u x Q R.cell R.parity).rows.length)
      (Fin (armHigherLocalPivot D M u x Q R.cell R.parity).rows.length) K)
    (ω : ρ) (left right : Fin N → K) (e : K)
    (hSelected : B ω=(armHigherLocalPivot D M u x Q R.cell R.parity).leading.map ev)
    (hA : ∀ i j, 0≤v (A i j)) (hUnit : v A.det=0)
    (hLeft : ∀ i, 0≤v (left i)) (hRight : ∀ i, 0≤v (right i))
    (hCompareB : ∀ i j, (1 : WithTop ℤ)≤v
      (A i j-Matrix.blockDiagonal B (er i) (ec j)))
    (hCompareR : ∀ i, (1 : WithTop ℤ)≤v
      (right i-if (er i).2=ω then
        ev (armHigherBorderDigit D M u x Q C
          ((armHigherLocalPivot D M u x Q R.cell R.parity).rows.get (er i).1) false) else 0))
    (hCompareL : ∀ i, (1 : WithTop ℤ)≤v
      (left i-if (ec i).2=ω then
        ev (armHigherBorderDigit D M u x Q R
          ((armHigherLocalPivot D M u x Q R.cell R.parity).cols.getD (ec i).1.val 0) false) else 0))
    (hCompareE : (1 : WithTop ℤ)≤v (e-
      match R.border,C.border with
      | false,false => ev (armHigherPivotEntry D M u x Q R.cell false R.period C.period)
      | true,true => 0
      | _,_ => if R.period=C.period then 1 else 0)) :
    (1 : WithTop ℤ)≤v
      (ev (armHigherPivotDet D M u x Q R.cell R.parity)*(e-left ⬝ᵥ (A⁻¹ *ᵥ right))-
        ev (armHigherLeadingSchur D M u x Q R C)) := by
  classical
  let l := fun i : Fin (armHigherLocalPivot D M u x Q R.cell R.parity).rows.length =>
    ev (armHigherBorderDigit D M u x Q R
      ((armHigherLocalPivot D M u x Q R.cell R.parity).cols.getD i.val 0) false)
  let r := fun i : Fin (armHigherLocalPivot D M u x Q R.cell R.parity).rows.length =>
    ev (armHigherBorderDigit D M u x Q C
      ((armHigherLocalPivot D M u x Q R.cell R.parity).rows.get i) false)
  let e₀ : K := match R.border,C.border with
    | false,false => ev (armHigherPivotEntry D M u x Q R.cell false R.period C.period)
    | true,true => 0
    | _,_ => if R.period=C.period then 1 else 0
  have hB (a : ρ) (i j) : 0≤v (B a i j) := by
    have h := edgeFar_integral_of_congr v (A (er.symm (i,a)) (ec.symm (j,a)))
      (Matrix.blockDiagonal B (i,a) (j,a)) (hA _ _) (by simpa using hCompareB (er.symm (i,a)) (ec.symm (j,a)))
    simpa only [Matrix.blockDiagonal_apply_eq] using h
  have hUnits : ∀ a, v (B a).det=0 := by
    apply edgeFarBlockUnits_of_congr v (A.submatrix er.symm ec.symm) B
    · intro i j; exact hA _ _
    · intro i j; simpa using hCompareB (er.symm i) (ec.symm j)
    · exact (det_reindex_val A er.symm ec.symm).trans hUnit
  have hl (i) : 0≤v (l i) := by
    have h := edgeFar_integral_of_congr v (left (ec.symm (i,ω))) (l i)
      (hLeft _) (by simpa only [Equiv.apply_symm_apply,ite_true] using hCompareL (ec.symm (i,ω)))
    exact h
  have hr (i) : 0≤v (r i) := by
    exact edgeFar_integral_of_congr v (right (er.symm (i,ω))) (r i)
      (hRight _) (by simpa only [Equiv.apply_symm_apply,ite_true] using hCompareR (er.symm (i,ω)))
  have h := armHigherLeadingSchur_residue_congr v er ec A B ω l r left right e e₀
    hA hUnit hB hUnits hl hr hRight hCompareB hCompareR hCompareL hCompareE
  rw [hSelected] at h
  have hd : ((armHigherLocalPivot D M u x Q R.cell R.parity).leading.map ev).det=
      ev (armHigherPivotDet D M u x Q R.cell R.parity) :=
    (ev.map_det _).symm
  rw [leadingSchur_eval D M u x Q R C ev]
  simpa only [hd] using h

#print axioms armHigherLeadingSchur_local_congr

private noncomputable def leadingSchur_native_left {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (i : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (a : Fin (armHigherBorderedPivotLabels M n p Q true).length) : K :=
  borderEntry (armHigherBorderedAmbient D M n p Q z)
    ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false))
    ((armHigherBorderedPivotLabels M n p Q false).getD a.val 0,false)

private noncomputable def leadingSchur_native_right {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (a : Fin (armHigherBorderedPivotLabels M n p Q true).length) : K :=
  borderEntry (armHigherBorderedAmbient D M n p Q z)
    ((armHigherBorderedPivotLabels M n p Q true).getD a.val 0,false)
    ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false))

private noncomputable def leadingSchur_native_corner {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) : K :=
  borderEntry (armHigherBorderedAmbient D M n p Q z)
    ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false))
    ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false))

private theorem leadingSchur_native_entry {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) :
    armHigherBorderedMatrix D M n deleted p Q z i j =
      leadingSchur_native_corner D M n deleted p Q z i j-
        leadingSchur_native_left D M n deleted p Q z i ⬝ᵥ
          ((armHigherBorderedPivotMatrix D M n p Q z)⁻¹ *ᵥ
            leadingSchur_native_right D M n deleted p Q z j) := by
  have h := schur_explicit_blocks (armHigherBorderedAmbient D M n p Q z)
    (armHigherBorderedPivotLabels M n p Q true) (armHigherBorderedPivotLabels M n p Q false)
    (armHigherBorderedLabels D M n deleted p Q true) (armHigherBorderedLabels D M n deleted p Q false)
  change translatedLownerSchur _ _ _ _ _ i j = _
  rw [h]
  simp only [Matrix.sub_apply,Matrix.mul_assoc]
  rfl

/-- A packet of raw leading block comparisons in the actual native indexing.
It contains no inverse, Schur estimate, projected digit or edge score. -/
def armHigherLeadingSchurRawBlocks (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) : Prop :=
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let u := p%armConductor D
  let x : ℚ := (p:ℚ)/n
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  let P := armHigherLocalPivot D M u x Q R.cell R.parity
  let A := armHigherBorderedPivotMatrix D M n p Q z
  let left := leadingSchur_native_left D M n deleted p Q z i
  let right := leadingSchur_native_right D M n deleted p Q z j
  let e := leadingSchur_native_corner D M n deleted p Q z i j
  (∀ a b, 0≤v (A a b)) ∧ (∀ a,0≤v (left a)) ∧ (∀ a,0≤v (right a)) ∧
    ∃ (er ec : Fin (armHigherBorderedPivotLabels M n p Q true).length ≃ Fin P.rows.length × Fin p)
      (B : Fin p → Matrix (Fin P.rows.length) (Fin P.rows.length) K) (ω : Fin p),
      B ω=P.leading.map ev ∧
      (∀ a b, (1 : WithTop ℤ)≤v (A a b-Matrix.blockDiagonal B (er a) (ec b))) ∧
      (∀ a, (1 : WithTop ℤ)≤v (right a-if (er a).2=ω then
        ev (armHigherBorderDigit D M u x Q C (P.rows.get (er a).1) false) else 0)) ∧
      (∀ a, (1 : WithTop ℤ)≤v (left a-if (ec a).2=ω then
        ev (armHigherBorderDigit D M u x Q R (P.cols.getD (ec a).1.val 0) false) else 0)) ∧
      (1 : WithTop ℤ)≤v (e-match R.border,C.border with
        | false,false => ev (armHigherPivotEntry D M u x Q R.cell false R.period C.period)
        | true,true => 0
        | _,_ => if R.period=C.period then 1 else 0)

/-- Raw native leading blocks, followed by the exact existing native Schur
identity, yield the last valuation clause of the shared near packet. -/
theorem armHigherLeadingSchur_native_of_blocks (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (R C : ArmHigherResidualType)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q z).det=0)
    (hRaw : armHigherLeadingSchurRawBlocks D M n deleted p Q z R C i j) :
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
    (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
      (ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q R.cell R.parity)*
        armHigherBorderedMatrix D M n deleted p Q z i j-
        ev (armHigherLeadingSchur D M (p%armConductor D) ((p:ℚ)/n) Q R C)) := by
  dsimp only
  obtain ⟨hA,hL,hR,er,ec,B,ω,hSelected,hB,hRight,hLeft,hE⟩ := hRaw
  rw [leadingSchur_native_entry]
  exact armHigherLeadingSchur_local_congr (GaussField.gaussVal p Unit) D M
    (p%armConductor D) ((p:ℚ)/n) Q R C
    (Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z)
    er ec _ B ω _ _ _ hSelected hA hUnit hL hR hB hRight hLeft hE

#print axioms leadingSchur_native_entry
#print axioms armHigherLeadingSchur_native_of_blocks

private theorem leadingSchur_periods_length (Q : ArmHigherPivotShape) (m : ℕ)
    (hEven : Q.alternatingPeriods=2*m) (b : Bool) :
    (armHigherPivotPeriods Q b).1.length=Q.principalPeriods+m ∧
      (armHigherPivotPeriods Q b).2.length=Q.principalPeriods+m := by
  rcases Q with ⟨kind,κ,alt,probe⟩
  dsimp only at hEven ⊢
  subst alt
  exact armHigherFoldPeriods_length κ m b

private theorem leadingSchur_native_square (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hp : 0<p) (hpodd : p%2=1) :
    (armHigherBorderedPivotLabels M n p Q false).length=
      (armHigherBorderedPivotLabels M n p Q true).length := by
  have hr := Fintype.card_congr (edgeFarNativeIndex M n p Q m hEven true hp hpodd)
  have hc := Fintype.card_congr (edgeFarNativeIndex M n p Q m hEven false hp hpodd)
  simp only [Fintype.card_prod,Fintype.card_fin] at hr hc
  omega

private noncomputable def leadingSchur_native_index (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (b side : Bool) (hp : 0<p) (hpodd : p%2=1) :
    Fin (armHigherBorderedPivotLabels M n p Q true).length ≃
      Fin (armHigherPivotPeriods Q b).1.length × Fin p :=
  let e : Fin p × Fin (Q.principalPeriods+m) ≃
      Fin (armHigherBorderedPivotLabels M n p Q true).length :=
    if side then edgeFarNativeIndex M n p Q m hEven true hp hpodd
    else (edgeFarNativeIndex M n p Q m hEven false hp hpodd).trans
      (finCongr (leadingSchur_native_square M n p Q m hEven hp hpodd))
  e.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin p))
    (finCongr (leadingSchur_periods_length Q m hEven b).1.symm)).trans (Equiv.prodComm _ _))

private theorem leadingSchur_native_index_getD (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (b side : Bool) (hp : 0<p) (hpodd : p%2=1)
    (a : Fin (armHigherBorderedPivotLabels M n p Q true).length) :
    (armHigherBorderedPivotLabels M n p Q side).getD a.val 0 =
      armHigherFoldResidueNode Q.principalPeriods m p ((n+armModeMoveAt M n 1)%2 == 0) side
        ((finCongr (leadingSchur_periods_length Q m hEven b).1)
          (leadingSchur_native_index M n p Q m hEven b side hp hpodd a).1,
          (leadingSchur_native_index M n p Q m hEven b side hp hpodd a).2) := by
  cases side
  · have h := edgeFarNativeIndex_getD M n p Q m hEven false hp hpodd
      ((edgeFarNativeIndex M n p Q m hEven false hp hpodd).symm
        ((finCongr (leadingSchur_native_square M n p Q m hEven hp hpodd).symm) a))
    simpa [leadingSchur_native_index] using h
  · have h := edgeFarNativeIndex_getD M n p Q m hEven true hp hpodd
      ((edgeFarNativeIndex M n p Q m hEven true hp hpodd).symm a)
    simpa [leadingSchur_native_index] using h

private theorem leadingSchur_native_index_mod (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (b side : Bool) (hp : 0<p) (hpodd : p%2=1)
    (a : Fin (armHigherBorderedPivotLabels M n p Q true).length) :
    (armHigherBorderedPivotLabels M n p Q side).getD a.val 0 % p =
      (leadingSchur_native_index M n p Q m hEven b side hp hpodd a).2.val := by
  rw [leadingSchur_native_index_getD M n p Q m hEven b side hp hpodd a]
  exact armHigherFoldResidueNode_mod ..

private noncomputable def leadingSchur_model {K : Type*} [CommRing K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m) (I : ArmHigherResidueCell) (b : Bool)
    (ev : Polynomial ℚ →+* K) (ω : Fin p) :
    Matrix (Fin (armHigherPivotPeriods Q b).1.length)
      (Fin (armHigherPivotPeriods Q b).1.length) K := fun i j =>
  ev (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false
    ((armHigherFoldResiduePeriods Q.principalPeriods m ((n+armModeMoveAt M n 1)%2 == 0)
      ω.val true).getD i.val 0)
    ((armHigherFoldResiduePeriods Q.principalPeriods m ((n+armModeMoveAt M n 1)%2 == 0)
      ω.val false).getD j.val 0))

private theorem leadingSchur_parity (ω n G : ℕ) (b : Bool)
    (hb : (ω+n+G)%2=if b then 1 else 0) :
    ((ω%2 == 0) != ((n+G)%2 == 0))=b := by
  have hw : ω%2<2 := Nat.mod_lt _ (by decide)
  have hn : (n+G)%2<2 := Nat.mod_lt _ (by decide)
  rw [show ω+n+G=ω+(n+G) by omega,Nat.add_mod] at hb
  cases b <;> simp_all <;> omega

private theorem leadingSchur_model_selected {K : Type*} [CommRing K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m) (I : ArmHigherResidueCell) (b : Bool)
    (ev : Polynomial ℚ →+* K) (ω : Fin p)
    (hb : (ω.val+n+armModeMoveAt M n 1)%2=if b then 1 else 0) :
    leadingSchur_model D M n p Q m hEven I b ev ω=
      (armHigherLocalPivot D M (p%armConductor D) ((p:ℚ)/n) Q I b).leading.map ev := by
  have hpar := leadingSchur_parity ω.val n (armModeMoveAt M n 1) b hb
  rcases Q with ⟨kind,κ,alt,probe⟩
  dsimp only at hEven ⊢
  subst alt
  ext i j
  simp only [leadingSchur_model,armHigherFoldResiduePeriods,hpar,armHigherLocalPivot,
    Matrix.map_apply,Matrix.of_apply]
  rw [List.get_eq_getElem,List.getElem_eq_getD 0]
  simp only [ite_true,Bool.false_eq_true,ite_false,armHigherPivotPeriods]

#print axioms leadingSchur_native_index_getD
#print axioms leadingSchur_model_selected

private theorem leadingSchur_native_index_div (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (b side : Bool) (hp : 0<p) (hpodd : p%2=1)
    (a : Fin (armHigherBorderedPivotLabels M n p Q true).length) :
    (armHigherBorderedPivotLabels M n p Q side).getD a.val 0 / p =
      (armHigherFoldResiduePeriods Q.principalPeriods m ((n+armModeMoveAt M n 1)%2 == 0)
        (leadingSchur_native_index M n p Q m hEven b side hp hpodd a).2.val side).getD
          (leadingSchur_native_index M n p Q m hEven b side hp hpodd a).1.val 0 := by
  rw [leadingSchur_native_index_getD M n p Q m hEven b side hp hpodd a,
    armHigherFoldResidueNode_div _ _ _ _ _ hp,List.get_eq_getElem,List.getElem_eq_getD 0]
  rfl

private noncomputable def leadingSchur_ideal {K : Type*} [CommRing K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (ev : Polynomial ℚ →+* K) (w t : ℕ) : K :=
  if w%p=t%p then ev (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false (w/p) (t/p)) else 0

set_option backward.isDefEq.respectTransparency false in
private theorem leadingSchur_ideal_pivot (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (I : ArmHigherResidueCell) (b : Bool) {K : Type*} [CommRing K] (ev : Polynomial ℚ →+* K)
    (hp : 0<p) (hpodd : p%2=1)
    (a c : Fin (armHigherBorderedPivotLabels M n p Q true).length) :
    leadingSchur_ideal D M n p Q I ev
      ((armHigherBorderedPivotLabels M n p Q true).getD a.val 0)
      ((armHigherBorderedPivotLabels M n p Q false).getD c.val 0) =
      Matrix.blockDiagonal (leadingSchur_model D M n p Q m hEven I b ev)
        (leadingSchur_native_index M n p Q m hEven b true hp hpodd a)
        (leadingSchur_native_index M n p Q m hEven b false hp hpodd c) := by
  simp only [leadingSchur_ideal,leadingSchur_native_index_mod M n p Q m hEven b true hp hpodd a,
    leadingSchur_native_index_mod M n p Q m hEven b false hp hpodd c,
    leadingSchur_native_index_div M n p Q m hEven b true hp hpodd a,
    leadingSchur_native_index_div M n p Q m hEven b false hp hpodd c,
    Matrix.blockDiagonal_apply]
  have he :
      ((leadingSchur_native_index M n p Q m hEven b true hp hpodd a).2.val=
        (leadingSchur_native_index M n p Q m hEven b false hp hpodd c).2.val) ↔
      (leadingSchur_native_index M n p Q m hEven b true hp hpodd a).2=
        (leadingSchur_native_index M n p Q m hEven b false hp hpodd c).2 := Fin.val_inj
  simp only [he]
  split_ifs with h
  · simp only [← h,leadingSchur_model]
  · rfl

#print axioms leadingSchur_ideal_pivot

private theorem leadingSchur_node_eq (w t p : ℕ) :
    w=t ↔ w%p=t%p ∧ w/p=t/p := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨hm,hd⟩
    have h := Nat.mod_add_div w p
    rw [hm,hd] at h
    exact h.symm.trans (Nat.mod_add_div t p)

private theorem leadingSchur_ideal_tag {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (ev : Polynomial ℚ →+* K) (a c : ℕ × Bool) :
    borderEntry (leadingSchur_ideal D M n p Q I ev) a c=
      if a.1%p=c.1%p then
        match a.2,c.2 with
        | false,false => ev (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false (a.1/p) (c.1/p))
        | true,true => 0
        | _,_ => if a.1/p=c.1/p then 1 else 0
      else 0 := by
  rcases a with ⟨w,s⟩
  rcases c with ⟨t,b⟩
  cases s <;> cases b <;> by_cases hm : w%p=t%p <;>
    simp [borderEntry,leadingSchur_ideal,leadingSchur_node_eq w t p,hm]

private theorem leadingSchur_ideal_symm {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (ev : Polynomial ℚ →+* K) (w t : ℕ) :
    leadingSchur_ideal D M n p Q I ev w t=leadingSchur_ideal D M n p Q I ev t w := by
  unfold leadingSchur_ideal
  by_cases hm : w%p=t%p
  · rw [if_pos hm,if_pos hm.symm]
    exact congrArg ev (armHigherFoldEntry_symm D M (p%armConductor D) ((p:ℚ)/n) Q I false _ _)
  · rw [if_neg hm,if_neg (Ne.symm hm)]

private theorem leadingSchur_ideal_tag_symm {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (ev : Polynomial ℚ →+* K) (a c : ℕ × Bool) :
    borderEntry (leadingSchur_ideal D M n p Q I ev) a c=
      borderEntry (leadingSchur_ideal D M n p Q I ev) c a := by
  rcases a with ⟨w,s⟩
  rcases c with ⟨t,b⟩
  cases s <;> cases b <;> simp only [borderEntry]
  · exact leadingSchur_ideal_symm D M n p Q I ev w t
  · simp only [eq_comm]
  · simp only [eq_comm]

private theorem leadingSchur_ideal_type_pivot {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m) (T : ArmHigherResidualType)
    (ev : Polynomial ℚ →+* K) (side : Bool) (hp : 0<p) (hpodd : p%2=1)
    (label : ℕ × Bool) (ω : Fin p)
    (hrole : T.border=label.2) (hperiod : label.1/p=T.period) (hmod : label.1%p=ω.val)
    (hpar : (ω.val+n+armModeMoveAt M n 1)%2=if T.parity then 1 else 0)
    (a : Fin (armHigherBorderedPivotLabels M n p Q true).length) :
    borderEntry (leadingSchur_ideal D M n p Q T.cell ev) label
      ((armHigherBorderedPivotLabels M n p Q side).getD a.val 0,false)=
      if (leadingSchur_native_index M n p Q m hEven T.parity side hp hpodd a).2=ω then
        ev (armHigherBorderDigit D M (p%armConductor D) ((p:ℚ)/n) Q T
          ((if side then (armHigherPivotPeriods Q T.parity).1 else
            (armHigherPivotPeriods Q T.parity).2).getD
              (leadingSchur_native_index M n p Q m hEven T.parity side hp hpodd a).1.val 0) false)
      else 0 := by
  have hparity := leadingSchur_parity ω.val n (armModeMoveAt M n 1) T.parity hpar
  have hLists : armHigherFoldResiduePeriods Q.principalPeriods m
      ((n+armModeMoveAt M n 1)%2 == 0) ω.val side=
        if side then (armHigherPivotPeriods Q T.parity).1 else (armHigherPivotPeriods Q T.parity).2 := by
    rcases Q with ⟨kind,κ,alt,probe⟩
    dsimp only at hEven ⊢
    subst alt
    unfold armHigherFoldResiduePeriods
    rw [hparity]
    rfl
  rw [leadingSchur_ideal_tag]
  simp only [hmod,hperiod,leadingSchur_native_index_mod M n p Q m hEven T.parity side hp hpodd a,
    leadingSchur_native_index_div M n p Q m hEven T.parity side hp hpodd a]
  by_cases hs : (leadingSchur_native_index M n p Q m hEven T.parity side hp hpodd a).2=ω
  · have hv : (leadingSchur_native_index M n p Q m hEven T.parity side hp hpodd a).2.val=ω.val := congrArg Fin.val hs
    simp only [hs,ite_true,hv,hLists]
    rw [← hrole]
    cases hb : T.border <;> simp [armHigherBorderDigit,hb]
  · have hv : ω.val≠(leadingSchur_native_index M n p Q m hEven T.parity side hp hpodd a).2.val := by
      intro h; exact hs (Fin.ext h.symm)
    simp only [hs,hv,ite_false]

#print axioms leadingSchur_ideal_type_pivot

private theorem leadingSchur_ordinary_mem (xs : List (ℕ × Bool)) (a : ℕ × Bool)
    (ha : a∈xs) (hb : a.2=false) : a.1∈(xs.filter fun b => !b.2).map Prod.fst := by
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simp [hb]⟩,rfl⟩

/-- All-residue raw leading ambient entries on the required finite rectangle.
The fixed formula cell only chooses the (constant) leading prefix digit. -/
def armHigherLeadingSchurAmbient (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) (I : ArmHigherResidueCell) : Prop :=
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  ∀ w∈armHigherBorderedPivotLabels M n p Q true ++
      ((armHigherBorderedLabels D M n deleted p Q true).filter fun a => !a.2).map Prod.fst,
    ∀ t∈armHigherBorderedPivotLabels M n p Q false ++
      ((armHigherBorderedLabels D M n deleted p Q false).filter fun a => !a.2).map Prod.fst,
      0≤v (armHigherBorderedAmbient D M n p Q z w t) ∧
      (1 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        (if w%p=t%p then ev (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false (w/p) (t/p)) else 0))

set_option backward.isDefEq.respectTransparency false in
/-- The concrete native residue dictionary constructs every raw Schur block
from raw ambient leading entries; no projected premise is retained. -/
theorem armHigherLeadingSchur_blocks_of_ambient (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit)
    (a : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.length)
    (b : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.length)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (ha : armHigherBorderedRowType D M n deleted p Q i=some a)
    (hb : armHigherBorderedColType D M n deleted p Q j=some b)
    (hn : 0<n) (hpodd : p%2=1) (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hRange : armHigherPivotTypeRange D M ((p:ℚ)/n) Q≤p)
    (hmod : ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1%p=
      ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1%p)
    (hAmbient : armHigherLeadingSchurAmbient D M n deleted p Q z
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a).cell) :
    armHigherLeadingSchurRawBlocks D M n deleted p Q z
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a)
      ((armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b) i j := by
  classical
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
  let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
  let pr := armHigherBorderedPivotLabels M n p Q true
  let pc := armHigherBorderedPivotLabels M n p Q false
  let rr := armHigherBorderedLabels D M n deleted p Q true
  let rc := armHigherBorderedLabels D M n deleted p Q false
  let lr := rr.getD i.val (0,false)
  let lc := rc.getD j.val (0,false)
  let A := armHigherBorderedAmbient D M n p Q z
  let A₀ := leadingSchur_ideal D M n p Q R.cell ev
  have hp : 0<p := (Fact.out : p.Prime).pos
  have hpc := leadingSchur_native_square M n p Q m hEven hp hpodd
  have hrc := armHigherBorderedLabels_length D M n deleted p Q hpc
  have hs := armHigherLeadingSchur_metadata D M n deleted p Q a b i j ha hb hn hRange hmod
  have hsame : R.cell=C.cell ∧ R.parity=C.parity := hs.1
  have hrPeriod : lr.1/p=R.period := hs.2.1
  have hcPeriod : lc.1/p=C.period := hs.2.2.1
  have hmod' : lr.1%p=lc.1%p := hmod
  have hrSpec := armHigherBorderedTypeIndex_spec D M n deleted p Q true lr a ha
  have hcSpec := armHigherBorderedTypeIndex_spec D M n deleted p Q false lc b hb
  change R.border=lr.2 ∧ (lr.1:ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p R at hrSpec
  change C.border=lc.2 ∧ (lc.1:ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p C at hcSpec
  obtain ⟨ω₀,hω₀,hrNode,hrPar⟩ := pivotCount_native_coordinates M n p R lr.1 hp hrSpec.2
  have hrMod : lr.1%p=ω₀ := by rw [hrNode]; simp [Nat.add_mod,Nat.mod_eq_of_lt hω₀]
  let ω : Fin p := ⟨ω₀,hω₀⟩
  have hcMod : lc.1%p=ω.val := hmod.symm.trans hrMod
  have hcPar : (ω.val+n+armModeMoveAt M n 1)%2=if C.parity then 1 else 0 := by
    rw [← hsame.2]; exact hrPar
  have hPr (k : Fin pr.length) : (pr.getD k.val 0,false)∈pr.map (fun w => (w,false)) ++ rr :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_,armHigherBordered_getD_mem pr rfl k,rfl⟩)
  have hPc (k : Fin pr.length) : (pc.getD k.val 0,false)∈pc.map (fun w => (w,false)) ++ rc :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_,armHigherBordered_getD_mem pc hpc k,rfl⟩)
  have hLr : lr∈pr.map (fun w => (w,false)) ++ rr :=
    List.mem_append_right _ (armHigherBordered_getD_mem rr rfl i)
  have hLc : lc∈pc.map (fun w => (w,false)) ++ rc :=
    List.mem_append_right _ (armHigherBordered_getD_mem rc hrc j)
  have hRow (x : ℕ × Bool) (hx : x∈pr.map (fun w => (w,false)) ++ rr) (hs : x.2=false) :
      x.1∈pr++(rr.filter fun a => !a.2).map Prod.fst := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hx
      exact List.mem_append_left _ (by simpa [← he] using hw)
    · exact List.mem_append_right _ (leadingSchur_ordinary_mem rr x hx hs)
  have hCol (x : ℕ × Bool) (hx : x∈pc.map (fun w => (w,false)) ++ rc) (hs : x.2=false) :
      x.1∈pc++(rc.filter fun a => !a.2).map Prod.fst := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hx
      exact List.mem_append_left _ (by simpa [← he] using hw)
    · exact List.mem_append_right _ (leadingSchur_ordinary_mem rc x hx hs)
  have hTag (x y : ℕ × Bool) (hx : x∈pr.map (fun w => (w,false)) ++ rr)
      (hy : y∈pc.map (fun w => (w,false)) ++ rc) :
      0≤v (borderEntry A x y) ∧ (1 : WithTop ℤ)≤v (borderEntry A x y-borderEntry A₀ x y) := by
    cases hxr : x.2 <;> cases hyr : y.2
    · simpa only [borderEntry,hxr,hyr,A,A₀,leadingSchur_ideal] using
        hAmbient x.1 (hRow x hx hxr) y.1 (hCol y hy hyr)
    all_goals (simp only [borderEntry,hxr,hyr]; first | (split_ifs <;> simp) | simp)
  let er := leadingSchur_native_index M n p Q m hEven R.parity true hp hpodd
  let ec := leadingSchur_native_index M n p Q m hEven R.parity false hp hpodd
  let B := leadingSchur_model D M n p Q m hEven R.cell R.parity ev
  refine ⟨(fun k l => (hTag _ _ (hPr k) (hPc l)).1),
    (fun k => (hTag _ _ hLr (hPc k)).1),(fun k => (hTag _ _ (hPr k) hLc).1),
    er,ec,B,ω,leadingSchur_model_selected D M n p Q m hEven R.cell R.parity ev ω hrPar,?_,?_,?_,?_⟩
  · intro k l
    have h := (hTag _ _ (hPr k) (hPc l)).2
    dsimp only [borderEntry,A₀] at h
    rw [leadingSchur_ideal_pivot D M n p Q m hEven R.cell R.parity ev hp hpodd] at h
    exact h
  · intro k
    have h := (hTag _ _ (hPr k) hLc).2
    have he := leadingSchur_ideal_type_pivot D M n p Q m hEven C ev true hp hpodd lc ω
      hcSpec.1 hcPeriod hcMod hcPar k
    rw [← hsame.1,← hsame.2] at he
    rw [leadingSchur_ideal_tag_symm D M n p Q R.cell ev,he] at h
    simpa only [ite_true,armHigherLocalPivot,List.get_eq_getElem,List.getElem_eq_getD 0,
      leadingSchur_native_right,pr,lc,rc,A,v,ev,er,C,R,K] using h
  · intro k
    have h := (hTag _ _ hLr (hPc k)).2
    have he := leadingSchur_ideal_type_pivot D M n p Q m hEven R ev false hp hpodd lr ω
      hrSpec.1 hrPeriod hrMod hrPar k
    rw [he] at h
    exact h
  · have h := (hTag _ _ hLr hLc).2
    rw [leadingSchur_ideal_tag] at h
    rw [if_pos hmod',hrPeriod,hcPeriod,← hrSpec.1,← hcSpec.1] at h
    exact h


#print axioms armHigherLeadingSchur_blocks_of_ambient

/-- Raw leading native ambient data, with the actual residue point rather
than a selected formula cell. Cross-residue leading entries are zero. -/
def armHigherLeadingSchurNativeAmbient (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit) : Prop :=
  let K := GaussField.GaussK p Unit
  let v := GaussField.gaussVal p Unit
  let ev := Polynomial.eval₂RingHom (algebraMap ℚ K) z
  ∀ w∈armHigherBorderedPivotLabels M n p Q true ++
      ((armHigherBorderedLabels D M n deleted p Q true).filter fun a => !a.2).map Prod.fst,
    ∀ t∈armHigherBorderedPivotLabels M n p Q false ++
      ((armHigherBorderedLabels D M n deleted p Q false).filter fun a => !a.2).map Prod.fst,
      0≤v (armHigherBorderedAmbient D M n p Q z w t) ∧
      (1 : WithTop ℤ)≤v (armHigherBorderedAmbient D M n p Q z w t-
        (if w%p=t%p then ev (armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q
          (armHigherAmbientPointCell n (w%p)) false (w/p) (t/p)) else 0))

private theorem leadingSchur_entry_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hp : 0<p)
    (hI : I∈armHigherResidueCells D M (p%armConductor D) ((p:ℚ)/n)) (w a b : ℕ) :
    armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q I false a b=
      armHigherPivotEntry D M (p%armConductor D) ((p:ℚ)/n) Q
        (armHigherAmbientPointCell n (w%p)) false a b := by
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  have hx : (0:ℚ)<(p:ℚ)/n := div_pos (by exact_mod_cast hp) hnQ
  obtain ⟨hlo,hw,hhi⟩ := armHigherResidueCells_bounds D M (p%armConductor D) hx hI
  have hmid0 : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hmid1 : armHigherCellMid I<(p:ℚ)/n := by unfold armHigherCellMid; linarith
  have hr0 : (0:ℚ)≤((w%p:ℕ):ℚ)/n := div_nonneg (Nat.cast_nonneg _) hnQ.le
  have hr1 : ((w%p:ℕ):ℚ)/n<(p:ℚ)/n :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.mod_lt w hp) hnQ
  have hm : armHigherCellMid (armHigherAmbientPointCell n (w%p))=((w%p:ℕ):ℚ)/n := by
    unfold armHigherCellMid armHigherAmbientPointCell; ring
  have hPrefix (j : ℕ) (derivative : Bool) := armHigherFoldLeadingPrefix_const D M hSupport
    (p%armConductor D) ((p:ℚ)/n) (armHigherCellMid I) (((w%p:ℕ):ℚ)/n)
    hx hmid0 hmid1 hr0 hr1 j derivative
  simp only [armHigherPivotEntry,hm,hPrefix]

/-- Exact branch (b) of the shared P6 packet. Its only analytic input is the
raw leading native ambient comparison, never a projected or Schur bound. -/
theorem armHigherLeadingSchur_native (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (z : GaussField.GaussK p Unit)
    (a : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.length)
    (b : Fin (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.length)
    (i j : Fin (armHigherBorderedLabels D M n deleted p Q true).length)
    (ha : armHigherBorderedRowType D M n deleted p Q i=some a)
    (hb : armHigherBorderedColType D M n deleted p Q j=some b)
    (hSupport : armHigherStructuredSupport D) (hn : 0<n) (hpodd : p%2=1)
    (m : ℕ) (hEven : Q.alternatingPeriods=2*m)
    (hRange : armHigherPivotTypeRange D M ((p:ℚ)/n) Q≤p)
    (hUnit : GaussField.gaussVal p Unit (armHigherBorderedPivotMatrix D M n p Q z).det=0)
    (hAmbient : armHigherLeadingSchurNativeAmbient D M n deleted p Q z) :
    let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
    let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
    let wr := ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0,false)).1
    let wc := ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0,false)).1
    let ev := Polynomial.eval₂RingHom (algebraMap ℚ (GaussField.GaussK p Unit)) z
    wr%p=wc%p →
      (R.cell=C.cell ∧ R.parity=C.parity) ∧ wr/p=R.period ∧ wc/p=C.period ∧
        ((wc:ℤ)-(wr:ℤ)).natAbs<p^2 ∧
          (1 : WithTop ℤ)≤GaussField.gaussVal p Unit
            (ev (armHigherPivotDet D M (p%armConductor D) ((p:ℚ)/n) Q R.cell R.parity)*
              armHigherBorderedMatrix D M n deleted p Q z i j-
              ev (armHigherLeadingSchur D M (p%armConductor D) ((p:ℚ)/n) Q R C)) := by
  dsimp only
  intro hmod
  let R := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).1.get a
  let C := (armHigherPivotTypes D M (p%armConductor D) ((p:ℚ)/n) Q).2.get b
  have hp : 0<p := (Fact.out : p.Prime).pos
  have hI := (leadingSchur_type_fields D M (p%armConductor D) ((p:ℚ)/n) Q true R (List.get_mem ..)).1
  have hCell : armHigherLeadingSchurAmbient D M n deleted p Q z R.cell := by
    intro w hw t ht
    obtain ⟨hi,hraw⟩ := hAmbient w hw t ht
    refine ⟨hi,?_⟩
    by_cases h : w%p=t%p
    · have he := leadingSchur_entry_cell D M n p Q R.cell hSupport hn hp hI w (w/p) (t/p)
      rw [if_pos h] at hraw ⊢
      rwa [← he] at hraw
    · simpa only [h,ite_false] using hraw
  have hRaw := armHigherLeadingSchur_blocks_of_ambient D M n deleted p Q z a b i j ha hb
    hn hpodd m hEven hRange hmod hCell
  have hs := armHigherLeadingSchur_metadata D M n deleted p Q a b i j ha hb hn hRange hmod
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,
    armHigherLeadingSchur_native_of_blocks D M n deleted p Q z R C i j hUnit hRaw⟩

#print axioms armHigherLeadingSchur_native
end CatalanCore.Uniform.Content.Generic.UR









