module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedBorder
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPencil
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPivot
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherTypeMass
public import CatalanCore.Uniform.Content.Generic.UR.ArmResidueError

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Matrix

/-- Native descriptor body from RowLownerTranslatedPolar:armNativePolarSource.
That declaration is private, so this public bridge exposes the identical record. -/
def armHigherBorderedSource (D : TranslatedArmDesign) : CauchyScheme :=
  ⟨D.collectedTerms, []⟩

/-- Native descriptor body from RowLownerTranslatedPolar:armNativePolarParams.
Only its visibility changes; geometry, terms and recentering use the same record. -/
def armHigherBorderedParams (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    Copied.CauchyRankParams :=
  { stride := n, depth := 0
    modes := [{ suffixRatio := armModeRankSuffix M
                extraSuffix := 0
                armMoves := D.collectedTerms.map fun t => armModeRankMove M t.1 }] }

/-- The formula shape in the actual shifted integer coordinate. The parity
is the native suffix-row parity in w=t+G. No enumeration membership is assumed. -/
def armHigherNativePivot (M : TranslatedArmMode) (n : ℕ) (Q : ArmHigherPivotShape) :
    TranslatedLownerPivot :=
  { firstPeriod := 0
    principalPeriods := Q.principalPeriods
    alternatingPeriods := Q.alternatingPeriods
    rowParity := (n + armModeMoveAt M n 1) % 2 == 0
    probeDegree := Q.probeDegree }

/-- Actual physical rows or columns in their native order, shifted by the
integer unit move. These lists enumerate exactly the chosen native minor. -/
noncomputable def armHigherNativePhysicalLabels (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (isRow : Bool) : List ℕ :=
  let F := armNativeFrame D M n deleted (0 : ℚ)
  (List.finRange F.n).map fun i =>
    (if isRow then F.xs i else F.ys i).toNat + armModeMoveAt M n 1

/-- The existing signed-prefix ambient pencil in native design coordinates.
Its physical submatrix is p^(H+1) times the native minor at the shifted probe. -/
noncomputable def armHigherBorderedAmbient {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) : ℕ → ℕ → K :=
  translatedLownerAmbient (armHigherBorderedSource D) (armHigherBorderedParams D M n)
    0 p (armHigherOrder D) Q.probeDegree z

/-- The actual pivot's row or column labels. -/
def armHigherBorderedPivotLabels (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) : List ℕ :=
  (armHigherNativePivot M n Q).labels p isRow

/-- Ordinary residual labels and unit-border labels for missing opposite
pivot nodes. The Boolean is true exactly for the unit-border role. -/
noncomputable def armHigherBorderedLabels (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) : List (ℕ × Bool) :=
  translatedLownerResidual
    (armHigherNativePhysicalLabels D M n deleted isRow)
    (armHigherBorderedPivotLabels M n p Q isRow)
    (armHigherBorderedPivotLabels M n p Q (!isRow))
    (armHigherNativePhysicalLabels D M n deleted (!isRow))

/-- The square pivot block of the normalized ambient pencil. Admission is
supplied by its caller; this definition is valid for every formula shape. -/
noncomputable def armHigherBorderedPivotMatrix {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (z : K) :
    Matrix (Fin (armHigherBorderedPivotLabels M n p Q true).length)
      (Fin (armHigherBorderedPivotLabels M n p Q true).length) K :=
  translatedLownerPivotBlock (armHigherBorderedAmbient D M n p Q z)
    (armHigherBorderedPivotLabels M n p Q true)
    (armHigherBorderedPivotLabels M n p Q false)

/-- The bordered residual Schur matrix. Equal residual row/column lengths
are proved from balanced pivot labels before its determinant is used. -/
noncomputable def armHigherBorderedMatrix {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (z : K) :
    Matrix (Fin (armHigherBorderedLabels D M n deleted p Q true).length)
      (Fin (armHigherBorderedLabels D M n deleted p Q true).length) K :=
  translatedLownerSchur (armHigherBorderedAmbient D M n p Q z)
    (armHigherBorderedPivotLabels M n p Q true)
    (armHigherBorderedPivotLabels M n p Q false)
    (armHigherBorderedLabels D M n deleted p Q true)
    (armHigherBorderedLabels D M n deleted p Q false)

/-- The formula index of a retained actual residual role. The fixed margin
removes physical endpoint/deletion strips; unmatched boundary labels map to none.
The classifier uses the already-defined TypeMass label sets, so P4 counts the
same physical/ordinary/opposite-border labels, including repeated formula types. -/
noncomputable def armHigherBorderedTypeIndex (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) (label : ℕ × Bool) :
    Option (Fin (if isRow then (armHigherPivotTypes D M (p % armConductor D)
      ((p : ℚ) / n) Q).1 else (armHigherPivotTypes D M (p % armConductor D)
      ((p : ℚ) / n) Q).2).length) := by
  classical
  let x : ℚ := (p : ℚ) / n
  let G := armModeMoveAt M n 1
  let cuts := (0 :: x :: armHigherResidueCuts D M x).toFinset
  let bad := armResidueBad cuts n p 4 (deleted.map (· + G))
  let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) x Q).1
    else (armHigherPivotTypes D M (p % armConductor D) x Q).2
  exact if ((label.1 % p : ℕ) : ℤ) ∈ bad then none else
    (List.finRange ts.length).find? fun i => decide
      ((ts.get i).border = label.2 ∧
        (label.1 : ℤ) - G ∈ armHigherTypeLabels M n p (ts.get i))

/-- Row type map consumed by the edge and counting pieces; none is a strip. -/
noncomputable def armHigherBorderedRowType (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape)
    (i : Fin (armHigherBorderedLabels D M n deleted p Q true).length) :
    Option (Fin (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1.length) :=
  armHigherBorderedTypeIndex D M n deleted p Q true
    ((armHigherBorderedLabels D M n deleted p Q true).getD i.val (0, false))

/-- Column type map, on the same square residual index as the Schur matrix. -/
noncomputable def armHigherBorderedColType (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape)
    (j : Fin (armHigherBorderedLabels D M n deleted p Q true).length) :
    Option (Fin (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2.length) :=
  armHigherBorderedTypeIndex D M n deleted p Q false
    ((armHigherBorderedLabels D M n deleted p Q false).getD j.val (0, false))


/-- Both physical lists have exactly the actual native minor's size. -/
theorem armHigherNativePhysicalLabels_length (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (side : Bool) :
    (armHigherNativePhysicalLabels D M n deleted side).length =
      (armNativeFrame D M n deleted (0 : ℚ)).n := by
  simp [armHigherNativePhysicalLabels]

/-- Native physical labels are never repeated. -/
theorem armHigherNativePhysicalLabels_nodup (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (side : Bool) :
    (armHigherNativePhysicalLabels D M n deleted side).Nodup := by
  let F := armNativeFrame D M n deleted (0 : ℚ)
  let node : Fin F.n → ℤ := fun i => if side then F.xs i else F.ys i
  have hnode : Function.Injective node := by
    cases side
    · exact F.hys
    · exact F.hxs
  have hnonneg (i : Fin F.n) : 0 ≤ node i := by
    cases side
    · exact lownerCellCols_nonneg _ _ _ _ _ i
    · exact lownerCellRows_nonneg _ _ _ _ _ i
  change ((List.finRange F.n).map fun i => (node i).toNat + armModeMoveAt M n 1).Nodup
  apply (List.nodup_finRange F.n).map
  intro i j hij
  apply hnode
  have he : (node i).toNat = (node j).toNat := Nat.add_right_cancel hij
  exact (Int.toNat_of_nonneg (hnonneg i)).symm.trans
    ((congrArg (fun a : ℕ => (a : ℤ)) he).trans (Int.toNat_of_nonneg (hnonneg j)))

/-- The actual native index reads back its shifted physical label. -/
theorem armHigherNativePhysicalLabels_get (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (side : Bool) :
    let F := armNativeFrame D M n deleted (0 : ℚ)
    ∀ i : Fin F.n, (armHigherNativePhysicalLabels D M n deleted side).getD i.val 0 =
      (if side then F.xs i else F.ys i).toNat + armModeMoveAt M n 1 := by
  dsimp only
  intro i
  rw [armHigherNativePhysicalLabels, List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

/-- Every classified role is exactly one of the existing TypeMass label sets. -/
theorem armHigherBorderedTypeIndex_spec (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (side : Bool) (label : ℕ × Bool)
    (a : Fin (if side then (armHigherPivotTypes D M (p % armConductor D)
      ((p : ℚ) / n) Q).1 else (armHigherPivotTypes D M (p % armConductor D)
      ((p : ℚ) / n) Q).2).length)
    (ha : armHigherBorderedTypeIndex D M n deleted p Q side label = some a) :
    let ts := if side then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
    (ts.get a).border = label.2 ∧ (label.1 : ℤ) - armModeMoveAt M n 1 ∈
      armHigherTypeLabels M n p (ts.get a) := by
  classical
  unfold armHigherBorderedTypeIndex at ha
  dsimp only at ha ⊢
  split at ha
  · simp at ha
  · have hh := List.find?_some ha
    exact of_decide_eq_true hh

private theorem armHigherBordered_getD_mem {α : Type*} [Inhabited α]
    (xs : List α) {m : ℕ} (hm : xs.length = m) (i : Fin m) : xs.getD i.val default ∈ xs := by
  subst m
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact List.getElem_mem i.isLt

/-- Cofactors prove inverse-entry integrality directly for an additive valuation. -/
private theorem armHigherBorderedInverse_integral {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) {m : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (hA : ∀ i j, 0 ≤ v (A i j)) (hu : v A.det = 0) :
    ∀ i j, 0 ≤ v (A⁻¹ i j) := by
  classical
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz, AddValuation.map_zero] at hu
    exact WithTop.top_ne_coe hu)
  have hAdj (i j : Fin m) : 0 ≤ v (A.adjugate i j) := by
    rw [Matrix.adjugate_apply]
    apply v_det_nonneg
    intro a b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp
    · change 0 ≤ v (Function.update A j (Pi.single i 1) a b)
      rw [Function.update_of_ne ha (Pi.single i 1) A]
      exact hA a b
  intro i j
  have hinv := Matrix.nonsing_inv_apply A hdet
  rw [show A⁻¹ i j = ((↑hdet.unit⁻¹ : K) • A.adjugate) i j from
      congrArg (fun B => B i j) hinv,
    Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, AddValuation.map_mul, AddValuation.map_inv, hu, neg_zero, zero_add]
  exact hAdj i j


/-- An integral ambient rectangle and a Gauss-unit pivot give integral
entries of the actual bordered Schur matrix. This intermediate algebra
contract is discharged by the caller's native digit comparison. -/
theorem armHigherBordered_integral {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (hpc : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length)
    (hrc : (armHigherBorderedLabels D M n deleted p Q false).length =
      (armHigherBorderedLabels D M n deleted p Q true).length)
    (hAmbient : ∀ w ∈ armHigherBorderedPivotLabels M n p Q true ++
        ((armHigherBorderedLabels D M n deleted p Q true).filter fun a => !a.2).map Prod.fst,
      ∀ t ∈ armHigherBorderedPivotLabels M n p Q false ++
        ((armHigherBorderedLabels D M n deleted p Q false).filter fun a => !a.2).map Prod.fst,
        0 ≤ v (armHigherBorderedAmbient D M n p Q z w t))
    (hu : v (armHigherBorderedPivotMatrix D M n p Q z).det = 0) :
    ∀ i j, 0 ≤ v (armHigherBorderedMatrix D M n deleted p Q z i j) := by
  classical
  let pr := armHigherBorderedPivotLabels M n p Q true
  let pc := armHigherBorderedPivotLabels M n p Q false
  let rr := armHigherBorderedLabels D M n deleted p Q true
  let rc := armHigherBorderedLabels D M n deleted p Q false
  let A := armHigherBorderedAmbient D M n p Q z
  let row (i : Fin rr.length) := rr.getD i.val (0, false)
  let col (j : Fin rr.length) := rc.getD j.val (0, false)
  let B : Matrix (Fin pr.length) (Fin rr.length) K := fun i j =>
    if (col j).2 then (if pr.getD i.val 0 = (col j).1 then 1 else 0)
    else A (pr.getD i.val 0) (col j).1
  let C : Matrix (Fin rr.length) (Fin pr.length) K := fun i j =>
    if (row i).2 then (if (row i).1 = pc.getD j.val 0 then 1 else 0)
    else A (row i).1 (pc.getD j.val 0)
  let E : Matrix (Fin rr.length) (Fin rr.length) K := fun i j =>
    match (row i).2, (col j).2 with
    | false, false => A (row i).1 (col j).1
    | true, false | false, true => if (row i).1 = (col j).1 then 1 else 0
    | true, true => 0
  have hPr (i : Fin pr.length) : pr.getD i.val 0 ∈ pr := armHigherBordered_getD_mem pr rfl i
  have hPc (i : Fin pr.length) : pc.getD i.val 0 ∈ pc := armHigherBordered_getD_mem pc hpc i
  have hRr (i : Fin rr.length) (hi : (row i).2 = false) :
      (row i).1 ∈ (rr.filter fun a => !a.2).map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨row i, List.mem_filter.mpr ⟨armHigherBordered_getD_mem rr rfl i, by simp [hi]⟩, rfl⟩
  have hRc (j : Fin rr.length) (hj : (col j).2 = false) :
      (col j).1 ∈ (rc.filter fun a => !a.2).map Prod.fst := by
    apply List.mem_map.mpr
    exact ⟨col j, List.mem_filter.mpr ⟨armHigherBordered_getD_mem rc hrc j, by simp [hj]⟩, rfl⟩
  have hB : ∀ i j, 0 ≤ v (B i j) := by
    intro i j
    cases hj : (col j).2
    · simpa only [B, hj, Bool.false_eq_true, if_false] using
        hAmbient _ (List.mem_append_left _ (hPr i)) _ (List.mem_append_right _ (hRc j hj))
    · simp only [B, hj, if_true]
      split_ifs <;> simp
  have hC : ∀ i j, 0 ≤ v (C i j) := by
    intro i j
    cases hi : (row i).2
    · simpa only [C, hi, Bool.false_eq_true, if_false] using
        hAmbient _ (List.mem_append_right _ (hRr i hi)) _ (List.mem_append_left _ (hPc j))
    · simp only [C, hi, if_true]
      split_ifs <;> simp
  have hE : ∀ i j, 0 ≤ v (E i j) := by
    intro i j
    cases hi : (row i).2 <;> cases hj : (col j).2
    · simpa only [E, hi, hj] using hAmbient _
        (List.mem_append_right _ (hRr i hi)) _ (List.mem_append_right _ (hRc j hj))
    · simp only [E, hi, hj]
      split_ifs <;> simp
    · simp only [E, hi, hj]
      split_ifs <;> simp
    · simp [E, hi, hj]
  have hPivot : ∀ i j, 0 ≤ v (translatedLownerPivotBlock A pr pc i j) := by
    intro i j
    exact hAmbient _ (List.mem_append_left _ (hPr i)) _ (List.mem_append_left _ (hPc j))
  have hInv := armHigherBorderedInverse_integral v _ hPivot hu
  have hMul {a b c : ℕ} (U : Matrix (Fin a) (Fin b) K) (V : Matrix (Fin b) (Fin c) K)
      (hU : ∀ i j, 0 ≤ v (U i j)) (hV : ∀ i j, 0 ≤ v (V i j)) :
      ∀ i j, 0 ≤ v ((U * V) i j) := by
    intro i j
    rw [Matrix.mul_apply]
    apply AddValuation.map_le_sum v
    intro t _
    rw [AddValuation.map_mul]
    exact add_nonneg (hU i t) (hV t j)
  have hProd := hMul _ _ (hMul _ _ hC hInv) hB
  intro i j
  change 0 ≤ v (E i j - (C * (translatedLownerPivotBlock A pr pc)⁻¹ * B) i j)
  exact (le_min (hE i j) (hProd i j)).trans (v.map_sub _ _)

/- Enumeration and unit-border algebra adapted from RowLownerTranslatedBorder.
The exported valuation theorem does not retain the determinant sign. -/
namespace BorderedExact

section Labels

variable {α : Type*} [DecidableEq α]

private def indexedGet [Inhabited α] (xs : List α) {n : ℕ} (i : Fin n) : α :=
  xs.getD i.val default

private def Enumerates {ι : Type*} (f : ι → α) (xs : List α) : Prop :=
  Function.Injective f ∧ ∀ x, x ∈ Set.range f ↔ x ∈ xs

private theorem indexedGet_enum [Inhabited α] {xs : List α} {n : ℕ}
    (hl : xs.length = n) (hn : xs.Nodup) :
    Enumerates (indexedGet xs : Fin n → α) xs := by
  subst n
  have hg (i : Fin xs.length) : indexedGet xs i = xs.get i := by
    simp [indexedGet, List.getD_eq_getElem, i.isLt]
  constructor
  · intro i j hij
    exact hn.injective_get (by simpa only [hg] using hij)
  · intro x
    simp only [Set.mem_range, hg, List.mem_iff_get]

private theorem enum_sum {ι κ : Type*} {xs ys : List α} {f : ι → α} {g : κ → α}
    (hf : Enumerates f xs) (hg : Enumerates g ys) (hd : xs.Disjoint ys) :
    Enumerates (Sum.elim f g) (xs ++ ys) := by
  constructor
  · intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hf.1 h)
      | inr j =>
        exact (hd ((hf.2 _).mp ⟨i, rfl⟩) ((hg.2 _).mp ⟨j, h.symm⟩)).elim
    | inr i =>
      cases b with
      | inl j =>
        exact (hd ((hf.2 _).mp ⟨j, rfl⟩) ((hg.2 _).mp ⟨i, h⟩)).elim
      | inr j => exact congrArg Sum.inr (hg.1 h)
  · intro x
    rw [List.mem_append, ← hf.2 x, ← hg.2 x]
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩

private noncomputable def enumEquiv {ι κ : Type*} {xs ys : List α}
    {f : ι → α} {g : κ → α} (hf : Enumerates f xs) (hg : Enumerates g ys)
    (hm : ∀ x, x ∈ xs ↔ x ∈ ys) : ι ≃ κ :=
  (Equiv.ofInjective f hf.1).trans
    ((Set.equivOfEq (Set.ext fun x => (hf.2 x).trans ((hm x).trans (hg.2 x).symm))).trans
      (Equiv.ofInjective g hg.1).symm)

private theorem enumEquiv_apply {ι κ : Type*} {xs ys : List α}
    {f : ι → α} {g : κ → α} (hf : Enumerates f xs) (hg : Enumerates g ys)
    (hm : ∀ x, x ∈ xs ↔ x ∈ ys) (i : ι) :
    g (enumEquiv hf hg hm i) = f i := by
  unfold enumEquiv
  simp only [Equiv.trans_apply, Equiv.apply_ofInjective_symm, Set.equivOfEq_apply]
  rfl

end Labels

section Bordered

variable {K : Type*} [Field K]

private theorem det_reindex_sign {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (e f : ι ≃ κ) :
    ∃ ε : ℤˣ, (M.submatrix e f).det = (ε : K) * M.det := by
  have hf : f = e.trans (e.symm.trans f) := by ext; simp
  rw [hf]
  change ∃ ε : ℤˣ, ((M.submatrix id (e.symm.trans f)).submatrix e e).det = _
  rw [det_submatrix_equiv_self, det_permute']
  exact ⟨Equiv.Perm.sign (e.symm.trans f), rfl⟩

private theorem labeled_det_sign {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [DecidableEq α] (A : α → α → K)
    {r c : ι → α} {r' c' : κ → α} {rs cs rs' cs' : List α}
    (hr : Enumerates r rs) (hc : Enumerates c cs)
    (hr' : Enumerates r' rs') (hc' : Enumerates c' cs')
    (hrm : ∀ x, x ∈ rs ↔ x ∈ rs') (hcm : ∀ x, x ∈ cs ↔ x ∈ cs') :
    ∃ ε : ℤˣ, (Matrix.of (fun i j => A (r i) (c j))).det =
      (ε : K) * (Matrix.of (fun i j => A (r' i) (c' j))).det := by
  let e := enumEquiv hr hr' hrm
  let f := enumEquiv hc hc' hcm
  have hm : (Matrix.of (fun i j => A (r' i) (c' j))).submatrix e f =
      Matrix.of (fun i j => A (r i) (c j)) := by
    ext i j
    simp only [submatrix_apply, of_apply, e, f, enumEquiv_apply]
  rw [← hm]
  exact det_reindex_sign _ _ _

private def tagged (xs : List ℕ) (b : Bool) : List (ℕ × Bool) :=
  xs.map fun n => (n, b)

private abbrev getTag (xs : List ℕ) (b : Bool) {n : ℕ} (i : Fin n) : ℕ × Bool :=
  (indexedGet xs i, b)

private theorem tag_enum {n : ℕ} (xs : List ℕ) (b : Bool) (hl : xs.length = n) (hn : xs.Nodup) :
    Enumerates (getTag xs b : Fin n → ℕ × Bool) (tagged xs b) := by
  have he := indexedGet_enum hl hn
  constructor
  · intro i j h
    exact he.1 (congrArg Prod.fst h)
  · intro item
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨_, (he.2 _).mp ⟨i, rfl⟩, rfl⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi⟩ := (he.2 w).mpr hw
      exact ⟨i, by simp only [getTag, hi]⟩

private def borderEntry (A : ℕ → ℕ → K) (i j : ℕ × Bool) : K :=
  match i.2, j.2 with
  | false, false => A i.1 j.1
  | true, false | false, true => if i.1 = j.1 then 1 else 0
  | true, true => 0

private theorem schur_explicit_blocks (A : ℕ → ℕ → K) (pr pc : List ℕ)
    (rr rc : List (ℕ × Bool)) :
    let r : Fin rr.length → ℕ × Bool := indexedGet rr
    let c : Fin rr.length → ℕ × Bool := indexedGet rc
    let B : Matrix (Fin pr.length) (Fin rr.length) K :=
      Matrix.of fun i j => borderEntry A (getTag pr false i) (c j)
    let C : Matrix (Fin rr.length) (Fin pr.length) K :=
      Matrix.of fun i j => borderEntry A (r i) (getTag pc false j)
    let D : Matrix (Fin rr.length) (Fin rr.length) K := Matrix.of fun i j => borderEntry A (r i) (c j)
    translatedLownerSchur A pr pc rr rc = D - C * (translatedLownerPivotBlock A pr pc)⁻¹ * B := by
  classical
  dsimp only
  let r : Fin rr.length → ℕ × Bool := indexedGet rr
  let c : Fin rr.length → ℕ × Bool := indexedGet rc
  let B' : Matrix (Fin pr.length) (Fin rr.length) K :=
    Matrix.of fun i j =>
      if (c j).2 then (if indexedGet pr i = (c j).1 then 1 else 0) else A (indexedGet pr i) (c j).1
  let C' : Matrix (Fin rr.length) (Fin pr.length) K :=
    Matrix.of fun i j =>
      if (r i).2 then (if (r i).1 = indexedGet pc j then 1 else 0) else A (r i).1 (indexedGet pc j)
  let D' : Matrix (Fin rr.length) (Fin rr.length) K :=
    Matrix.of fun i j => match (r i).2, (c j).2 with
      | false, false => A (r i).1 (c j).1
      | true, false | false, true => if (r i).1 = (c j).1 then 1 else 0
      | true, true => 0
  change D' - C' * (translatedLownerPivotBlock A pr pc)⁻¹ * B' = _
  have hB : B' = Matrix.of (fun (i : Fin pr.length) (j : Fin rr.length) =>
      borderEntry A (getTag pr false i) (c j)) := by
    ext i j
    cases h : (c j).2 <;> simp [B', borderEntry, h]
  have hC : C' = Matrix.of (fun (i : Fin rr.length) (j : Fin pr.length) =>
      borderEntry A (r i) (getTag pc false j)) := by
    ext i j
    cases h : (r i).2 <;> simp [C', borderEntry, h]
  have hD : D' = Matrix.of (fun i j => borderEntry A (r i) (c j)) := by
    ext i j
    cases hi : (r i).2 <;> cases hj : (c j).2 <;> simp [D', borderEntry, hi, hj]
  rw [hB, hC, hD]

private theorem mem_tagged {xs : List ℕ} {b : Bool} {i : ℕ × Bool} :
    i ∈ tagged xs b ↔ i.1 ∈ xs ∧ i.2 = b := by
  rcases i with ⟨w, role⟩
  simp [tagged, eq_comm]

private theorem tagged_nodup (xs : List ℕ) (b : Bool) (h : xs.Nodup) :
    (tagged xs b).Nodup :=
  h.map (fun _ _ he => congrArg Prod.fst he)

private theorem tagged_disjoint {xs ys : List ℕ} {b c : Bool}
    (h : b ≠ c ∨ xs.Disjoint ys) : (tagged xs b).Disjoint (tagged ys c) := by
  intro x hx hy
  obtain ⟨hx, hb⟩ := mem_tagged.mp hx
  obtain ⟨hy, hc⟩ := mem_tagged.mp hy
  exact h.elim (fun hn => hn (hb.symm.trans hc)) (fun hd => hd hx hy)

private def omitLabels (xs ys : List ℕ) : List ℕ := xs.filter (fun w => w ∉ ys)

private theorem mem_omit {xs ys : List ℕ} {w : ℕ} :
    w ∈ omitLabels xs ys ↔ w ∈ xs ∧ w ∉ ys := by
  simp [omitLabels]

private theorem omit_disjoint (xs ys : List ℕ) : ys.Disjoint (omitLabels xs ys) :=
  fun _ hy hx => (mem_omit.mp hx).2 hy

private theorem border_partition (xs ys ps qs : List ℕ) (item : ℕ × Bool) :
    item ∈ tagged ps false ++ translatedLownerResidual xs ps qs ys ↔
      item ∈ tagged xs false ++ (tagged (omitLabels ps xs) false ++ tagged (omitLabels qs ys) true) := by
  change item ∈ tagged ps false ++
    (tagged (omitLabels xs ps) false ++ tagged (omitLabels qs ys) true) ↔ _
  rcases item with ⟨n, flag⟩
  cases flag <;>
    simp only [List.mem_append, mem_tagged,
      mem_omit, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false, false_or] <;>
    tauto

private theorem residual_nodup (xs ys ps qs : List ℕ) (hx : xs.Nodup) (hq : qs.Nodup) :
    (translatedLownerResidual xs ps qs ys).Nodup := by
  change (tagged (omitLabels xs ps) false ++ tagged (omitLabels qs ys) true).Nodup
  refine List.nodup_append.mpr ⟨tagged_nodup _ _ (hx.filter _), tagged_nodup _ _ (hq.filter _), ?_⟩
  intro a ha b hb he
  exact tagged_disjoint (Or.inl (by decide : false ≠ true)) ha (he ▸ hb)

private theorem pivot_residual_disjoint (xs ys ps qs : List ℕ) :
    (tagged ps false).Disjoint (translatedLownerResidual xs ps qs ys) := by
  intro a ha hb
  change a ∈ tagged (omitLabels xs ps) false ++ tagged (omitLabels qs ys) true at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact (tagged_disjoint (Or.inr (omit_disjoint xs ps)) ha hb)
  · exact (tagged_disjoint (Or.inl (by decide : false ≠ true)) ha hb)

private theorem schur_det_identity (A : ℕ → ℕ → K) (pr pc : List ℕ)
    (rr rc : List (ℕ × Bool)) (hu : IsUnit (translatedLownerPivotBlock A pr pc).det) :
    let r : Fin pr.length ⊕ Fin rr.length → ℕ × Bool :=
      Sum.elim (getTag pr false) (indexedGet rr)
    let c : Fin pr.length ⊕ Fin rr.length → ℕ × Bool :=
      Sum.elim (getTag pc false) (indexedGet rc)
    (Matrix.of (fun i j => borderEntry A (r i) (c j))).det =
      (translatedLownerPivotBlock A pr pc).det * (translatedLownerSchur A pr pc rr rc).det := by
  classical
  dsimp only
  let pivot := translatedLownerPivotBlock A pr pc
  let r : Fin rr.length → ℕ × Bool := indexedGet rr
  let c : Fin rr.length → ℕ × Bool := indexedGet rc
  let B : Matrix (Fin pr.length) (Fin rr.length) K :=
    Matrix.of fun i j => borderEntry A (getTag pr false i) (c j)
  let C : Matrix (Fin rr.length) (Fin pr.length) K :=
    Matrix.of fun i j => borderEntry A (r i) (getTag pc false j)
  let D := Matrix.of fun i j => borderEntry A (r i) (c j)
  have pull : (Matrix.of fun i j => borderEntry A
      (Sum.elim (getTag pr false) r i) (Sum.elim (getTag pc false) c j)) =
      Matrix.fromBlocks pivot B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  letI := Matrix.invertibleOfIsUnitDet pivot hu
  rw [pull, Matrix.det_fromBlocks₁₁]
  rw [Matrix.invOf_eq_nonsing_inv]
  rw [schur_explicit_blocks]

private theorem physical_det_identity (A : ℕ → ℕ → K) (xs ys pr pc : List ℕ)
    (hy : ys.length = xs.length) (hxN : xs.Nodup) (hyN : ys.Nodup)
    (hpr : pr.Nodup) (hpc : pc.Nodup) :
    let mr := omitLabels pr xs
    let mc := omitLabels pc ys
    let r : Fin xs.length ⊕ (Fin mr.length ⊕ Fin mc.length) → ℕ × Bool :=
      Sum.elim (getTag xs false) (Sum.elim (getTag mr false) (getTag mc true))
    let c : Fin xs.length ⊕ (Fin mr.length ⊕ Fin mc.length) → ℕ × Bool :=
      Sum.elim (getTag ys false) (Sum.elim (getTag mr true) (getTag mc false))
    (Matrix.of (fun i j => borderEntry A (r i) (c j))).det =
      (translatedLownerPivotBlock A xs ys).det := by
  classical
  dsimp only
  let mr := omitLabels pr xs
  let mc := omitLabels pc ys
  let residualRow : Fin mr.length ⊕ Fin mc.length → ℕ × Bool :=
    Sum.elim (getTag mr false) (getTag mc true)
  let κ : Fin mr.length ⊕ Fin mc.length → ℕ × Bool :=
    Sum.elim (getTag mr true) (getTag mc false)
  let upper := Matrix.of (fun (i : Fin xs.length) (j : Fin mr.length ⊕ Fin mc.length) =>
    borderEntry A (getTag xs false i) (κ j))
  let lower := Matrix.of (fun (i : Fin mr.length ⊕ Fin mc.length) (j : Fin xs.length) =>
    borderEntry A (residualRow i) (getTag ys false j))
  let mixed := Matrix.of (fun (i : Fin mr.length) (j : Fin mc.length) =>
    A (indexedGet mr i) (indexedGet mc j))
  let residual := Matrix.of (fun i j => borderEntry A (residualRow i) (κ j))
  have hmr := indexedGet_enum (n := mr.length) rfl (hpr.filter (fun w => w ∉ xs))
  have hmc := indexedGet_enum (n := mc.length) rfl (hpc.filter (fun w => w ∉ ys))
  have hys := indexedGet_enum hy hyN
  have hz : ∀ (i : Fin mc.length) (j : Fin xs.length), indexedGet mc i ≠ indexedGet ys j := by
    intro i j he
    exact omit_disjoint pc ys ((hys.2 _).mp ⟨j, rfl⟩) ((hmc.2 _).mp ⟨i, he⟩)
  have hreorder : (Matrix.of fun i j => borderEntry A
      (Sum.elim (getTag xs false) residualRow i) (Sum.elim (getTag ys false) κ j)) =
    Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) upper lower residual := by
    ext i j
    cases i <;> cases j <;> rfl
  let upperRight := Matrix.of (fun (i : Fin xs.length) (j : Fin mc.length) =>
    A (indexedGet xs i) (indexedGet mc j))
  let lowerLeft := Matrix.of (fun (i : Fin mr.length) (j : Fin xs.length) =>
    A (indexedGet mr i) (indexedGet ys j))
  have hxs := indexedGet_enum (n := xs.length) rfl hxN
  have hrZero : ∀ (i : Fin xs.length) (j : Fin mr.length), indexedGet xs i ≠ indexedGet mr j := by
    intro i j he
    exact omit_disjoint pr xs ((hxs.2 _).mp ⟨i, rfl⟩) ((hmr.2 _).mp ⟨j, he.symm⟩)
  have hTail : (Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) upper lower residual).det =
      (translatedLownerPivotBlock A xs ys).det := by
    let rs := Equiv.sumAssoc (Fin xs.length) (Fin mr.length) (Fin mc.length)
    have hBlock : (Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) upper lower residual).submatrix rs rs =
        Matrix.fromBlocks
          (Matrix.fromBlocks (translatedLownerPivotBlock A xs ys) 0 lowerLeft 1)
          (Matrix.fromRows upperRight mixed) 0 1 := by
      rw [← hreorder]
      ext (i | i) (j | j)
      · cases i with
        | inl i =>
          cases j with
          | inl j => rfl
          | inr j =>
            change (if indexedGet xs i = indexedGet mr j then (1 : K) else 0) = 0
            simp only [if_neg (hrZero i j)]
        | inr i =>
          cases j with
          | inl j => rfl
          | inr j =>
            change (if indexedGet mr i = indexedGet mr j then 1 else 0) = _
            rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            exact if_congr ⟨fun h => hmr.1 h, congrArg _⟩ rfl rfl
      · cases i <;> rfl
      · cases j with
        | inl j =>
          change (if indexedGet mc i = indexedGet ys j then (1 : K) else 0) = 0
          simp only [if_neg (hz i j)]
        | inr j => rfl
      · change (if indexedGet mc i = indexedGet mc j then 1 else 0) = _
        rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        exact if_congr ⟨fun h => hmc.1 h, congrArg _⟩ rfl rfl
    rw [← det_submatrix_equiv_self rs, hBlock, det_fromBlocks_zero₂₁, det_one, mul_one,
      det_fromBlocks_zero₁₂, det_one, mul_one]
  rw [hreorder, hTail]

theorem determinant_identity (A : ℕ → ℕ → K) (xs ys pr pc : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup) (hp : pr.Nodup) (hq : pc.Nodup)
    (hl : ys.length = xs.length) (hpivot : pc.length = pr.length)
    (hs : (translatedLownerResidual ys pc pr xs).length =
      (translatedLownerResidual xs pr pc ys).length)
    (hu : IsUnit (translatedLownerPivotBlock A pr pc).det) :
    ∃ ε : ℤˣ, (translatedLownerPivotBlock A xs ys).det =
      (ε : K) * (translatedLownerPivotBlock A pr pc).det *
        (translatedLownerSchur A pr pc (translatedLownerResidual xs pr pc ys)
          (translatedLownerResidual ys pc pr xs)).det := by
  classical
  let rr := translatedLownerResidual xs pr pc ys
  let rc := translatedLownerResidual ys pc pr xs
  let mr := omitLabels pr xs
  let mc := omitLabels pc ys
  have hr := enum_sum (tag_enum pr false rfl hp) (indexedGet_enum (n := rr.length) rfl
    (residual_nodup xs ys pr pc hx hq)) (pivot_residual_disjoint xs ys pr pc)
  have hc := enum_sum (tag_enum pc false hpivot hq) (indexedGet_enum (n := rr.length) hs
    (residual_nodup ys xs pc pr hy hp)) (pivot_residual_disjoint ys xs pc pr)
  have hmR := tag_enum mr false rfl (hp.filter (fun w => w ∉ xs))
  have hmC := tag_enum mc true rfl (hq.filter (fun w => w ∉ ys))
  have hR := enum_sum (tag_enum xs false rfl hx)
    (enum_sum hmR hmC (tagged_disjoint (Or.inl (by decide))))
    (by
      intro z hz hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact tagged_disjoint (Or.inr (omit_disjoint pr xs)) hz hmem
      · exact tagged_disjoint (Or.inl (by decide : false ≠ true)) hz hmem)
  have hC := enum_sum (tag_enum ys false hl hy)
    (enum_sum (tag_enum mr true rfl (hp.filter (fun w => w ∉ xs)))
      (tag_enum mc false rfl (hq.filter (fun w => w ∉ ys)))
      (tagged_disjoint (Or.inl (by decide))))
    (by
      intro z hz hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact tagged_disjoint (Or.inl (by decide : false ≠ true)) hz hmem
      · exact tagged_disjoint (Or.inr (omit_disjoint pc ys)) hz hmem)
  obtain ⟨ε, hPerm⟩ := labeled_det_sign (borderEntry A) hR hC hr hc
    (fun w => (border_partition xs ys pr pc w).symm)
    (fun w => ((border_partition ys xs pc pr w).trans (by
      simp only [List.mem_append, mr, mc]; tauto)).symm)
  refine ⟨ε, ?_⟩
  rw [physical_det_identity A xs ys pr pc hl hx hy hp hq] at hPerm
  rw [schur_det_identity A pr pc rr rc hu] at hPerm
  exact hPerm.trans (mul_assoc _ _ _).symm

end Bordered

end BorderedExact

/-- The actual residual determinant factors the selected ambient minor,
with the single row/column permutation sign retained. -/
theorem armHigherBordered_det_factor {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (hpr : (armHigherBorderedPivotLabels M n p Q true).Nodup)
    (hpc : (armHigherBorderedPivotLabels M n p Q false).Nodup)
    (hpivot : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length)
    (hs : (armHigherBorderedLabels D M n deleted p Q false).length =
      (armHigherBorderedLabels D M n deleted p Q true).length)
    (hu : IsUnit (armHigherBorderedPivotMatrix D M n p Q z).det) :
    ∃ ε : ℤˣ, (translatedLownerPivotBlock (armHigherBorderedAmbient D M n p Q z)
        (armHigherNativePhysicalLabels D M n deleted true)
        (armHigherNativePhysicalLabels D M n deleted false)).det =
      (ε : K) * (armHigherBorderedPivotMatrix D M n p Q z).det *
        (armHigherBorderedMatrix D M n deleted p Q z).det := by
  exact BorderedExact.determinant_identity _ _ _ _ _
    (armHigherNativePhysicalLabels_nodup D M n deleted true)
    (armHigherNativePhysicalLabels_nodup D M n deleted false) hpr hpc
    (by simp only [armHigherNativePhysicalLabels_length]) hpivot hs hu

/-- A Gauss-unit pivot cancels exactly from the physical/residual valuation. -/
theorem armHigherBordered_det_val {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ))
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (hpr : (armHigherBorderedPivotLabels M n p Q true).Nodup)
    (hpc : (armHigherBorderedPivotLabels M n p Q false).Nodup)
    (hpivot : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length)
    (hs : (armHigherBorderedLabels D M n deleted p Q false).length =
      (armHigherBorderedLabels D M n deleted p Q true).length)
    (hu : v (armHigherBorderedPivotMatrix D M n p Q z).det = 0) :
    v (translatedLownerPivotBlock (armHigherBorderedAmbient D M n p Q z)
        (armHigherNativePhysicalLabels D M n deleted true)
        (armHigherNativePhysicalLabels D M n deleted false)).det =
      v (armHigherBorderedMatrix D M n deleted p Q z).det := by
  exact translatedLownerBordered_det_val _ _ _ _ _
    (armHigherNativePhysicalLabels_nodup D M n deleted true)
    (armHigherNativePhysicalLabels_nodup D M n deleted false) hpr hpc
    (by simp only [armHigherNativePhysicalLabels_length]) hpivot hs hu

/-- Native pivot labels are nodup independently of shape admission.
Proof follows the private label lemma in RowLownerTranslatedPivot. -/
theorem armHigherBorderedPivotLabels_nodup (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (side : Bool) :
    (armHigherBorderedPivotLabels M n p Q side).Nodup := by
  unfold armHigherBorderedPivotLabels TranslatedLownerPivot.labels
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => by omega),
    (List.nodup_range.map (fun _ _ h => by omega)).filter _, ?_⟩
  intro a ha c hc h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  have hi' := List.mem_range.mp hi
  omega

private theorem bordered_filter_count (xs ys : List ℕ) (hx : xs.Nodup) :
    (xs.filter fun w => w ∉ ys).length + (xs.toFinset ∩ ys.toFinset).card = xs.length := by
  classical
  have hset : (xs.filter fun w => w ∉ ys).toFinset = xs.toFinset \ ys.toFinset := by
    ext w
    simp
  have hc := Finset.card_sdiff_add_card_inter xs.toFinset ys.toFinset
  rw [← hset, List.toFinset_card_of_nodup (hx.filter _),
    List.toFinset_card_of_nodup hx] at hc
  exact hc

/-- A balanced pivot gives a square residual even when it misses physical nodes. -/
theorem armHigherBorderedLabels_length (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape)
    (hpivot : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length) :
    (armHigherBorderedLabels D M n deleted p Q false).length =
      (armHigherBorderedLabels D M n deleted p Q true).length := by
  let xs := armHigherNativePhysicalLabels D M n deleted true
  let ys := armHigherNativePhysicalLabels D M n deleted false
  let pr := armHigherBorderedPivotLabels M n p Q true
  let pc := armHigherBorderedPivotLabels M n p Q false
  have hx := armHigherNativePhysicalLabels_nodup D M n deleted true
  have hy := armHigherNativePhysicalLabels_nodup D M n deleted false
  have hp := armHigherBorderedPivotLabels_nodup M n p Q true
  have hq := armHigherBorderedPivotLabels_nodup M n p Q false
  have h1 := bordered_filter_count xs pr hx
  have h2 := bordered_filter_count pr xs hp
  have h3 := bordered_filter_count ys pc hy
  have h4 := bordered_filter_count pc ys hq
  have hl : ys.length = xs.length := by simp [xs, ys, armHigherNativePhysicalLabels_length]
  rw [Finset.inter_comm pr.toFinset] at h2
  rw [Finset.inter_comm pc.toFinset] at h4
  change (translatedLownerResidual ys pc pr xs).length =
    (translatedLownerResidual xs pr pc ys).length
  simp only [translatedLownerResidual, List.length_append, List.length_map]
  change pc.length = pr.length at hpivot
  omega

/-- The corrected native normalization comparison. The explicit physical
matrix identity is supplied by the native coordinate bridge; the Gauss
probe comparison itself is the existing exported theorem. -/
theorem armHigherBordered_native_compare {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (z : K) (b : ℕ)
    (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hz : TranslatedLownerGaussProbe v p z)
    (hpivot : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length)
    (hu : v (armHigherBorderedPivotMatrix D M n p Q z).det = 0)
    (hPhysical : (translatedLownerPivotBlock (armHigherBorderedAmbient D M n p Q z)
        (armHigherNativePhysicalLabels D M n deleted true)
        (armHigherNativePhysicalLabels D M n deleted false)).det =
      ((armNativeFrame D M n deleted (z / (p : K)^b)).normA (p : K) (armHigherOrder D)).det) :
    ((-(((armHigherOrder D + 1) * (armNativeFrame D M n deleted (0 : ℚ)).n : ℕ) : ℤ)) : WithTop ℤ) +
      v (armHigherBorderedMatrix D M n deleted p Q z).det ≤
        v (armNativeFrame D M n deleted z).lowner.det := by
  have hv := armHigherBordered_det_val v D M n deleted p Q z
    (armHigherBorderedPivotLabels_nodup M n p Q true)
    (armHigherBorderedPivotLabels_nodup M n p Q false) hpivot
    (armHigherBorderedLabels_length D M n deleted p Q hpivot) hu
  rw [hPhysical, CauchyFrame.v_det_normA hP] at hv
  calc
    _ = v (armNativeFrame D M n deleted (z / (p : K)^b)).lowner.det := by
      rw [← hv]
      change ((-(((armHigherOrder D + 1) * (armNativeFrame D M n deleted (0 : ℚ)).n : ℕ) : ℤ)) : WithTop ℤ) +
        (((((armHigherOrder D + 1) * (armNativeFrame D M n deleted (0 : ℚ)).n : ℕ) : ℤ) : WithTop ℤ) + _) = _
      exact LinearOrderedAddCommGroupWithTop.neg_add_cancel_left_of_ne_top WithTop.coe_ne_top _
    _ ≤ _ := armNativePivotProbe_compare D M n deleted hp hpv z b hz

#print axioms armHigherBorderedPivotLabels_nodup
#print axioms armHigherBorderedLabels_length
#print axioms armHigherBordered_native_compare
#print axioms armHigherBordered_det_factor
#print axioms armHigherBordered_det_val
#print axioms armHigherNativePhysicalLabels_length
#print axioms armHigherNativePhysicalLabels_nodup
#print axioms armHigherNativePhysicalLabels_get
#print axioms armHigherBorderedTypeIndex_spec
#print axioms armHigherBordered_integral

end CatalanCore.Uniform.Content.Generic.UR
