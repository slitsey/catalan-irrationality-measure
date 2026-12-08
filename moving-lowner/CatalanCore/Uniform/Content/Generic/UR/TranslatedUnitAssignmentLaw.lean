module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherUnitAssignment
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentNative
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentDigits
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCosts
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentExceptionalCost
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentNativeCover
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCount
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentPhysical
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentNative
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentDigits
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCover
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCosts
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentExceptionalCost
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentNativeCover
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCount
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentPhysical
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherTypeMass
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open Finset HOL GaussField Copied

/-! ### Gate lemmas (restated for `armHigherUnitOnly`) -/

private theorem ua_gate_terms (D : TranslatedArmDesign) (h : armHigherUnitOnly D = true) :
    ∀ a ∈ D.collectedTerms, a.1 = 1 := by
  intro a ha
  have hs : a.1 ∈ D.shifts := by
    simp only [TranslatedArmDesign.shifts, List.mem_eraseDups, List.mem_map]
    exact ⟨a, ha, rfl⟩
  simp only [armHigherUnitOnly, List.all_eq_true, beq_iff_eq] at h
  exact h _ hs

private theorem ua_gate_noHalf (D : TranslatedArmDesign) (h : armHigherUnitOnly D = true) :
    D.shifts.contains (1 / 2) = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have hs := List.contains_iff_mem.mp hh
  simp only [armHigherUnitOnly, List.all_eq_true, beq_iff_eq] at h
  have he := h _ hs
  norm_num at he

/-! ### Native type lists of the empty pivot -/

private theorem ua_flatMap_if {α β : Type} (xs : List α) (p : α → Bool) (f : α → β) :
    (xs.flatMap (fun a => if p a then [f a] else [])) = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases ha : p a <;> simp [ha, ih]

private theorem ua_types_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (side : Bool) :
    (if side then (armHigherPivotTypes D M u x armHigherEmptyPivot).1
      else (armHigherPivotTypes D M u x armHigherEmptyPivot).2) =
      (armHigherResidueCells D M u x).flatMap (fun I =>
        [false, true].flatMap (fun b =>
          ((List.range (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)).filter
            (fun j : ℕ =>
              let y := (j : ℚ) * x + armHigherCellMid I
              decide (armModeRankMove M 1 ≤ y ∧ y < armModeRankMove M 1 + 1) ||
                (decide (armModeRankMove M 1 + 1 ≤ y ∧
                  y < armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) &&
                    (armHigherRowParity j b == side)))).map
              (fun j : ℕ => (⟨I, b, j, false⟩ : ArmHigherResidualType)))) := by
  simp only [← ua_flatMap_if]
  cases side <;>
    simp [armHigherPivotTypes, armHigherPivotPeriods, armHigherEmptyPivot]

private def uaPres (M : TranslatedArmMode) (x : ℚ) (I : ArmHigherResidueCell) (b : Bool)
    (j : ℕ) (side : Bool) : Bool :=
  let y := (j : ℚ) * x + armHigherCellMid I
  decide (armModeRankMove M 1 ≤ y ∧ y < armModeRankMove M 1 + 1) ||
    (decide (armModeRankMove M 1 + 1 ≤ y ∧
      y < armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) &&
        (armHigherRowParity j b == side))

private theorem ua_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (side : Bool) (T : ArmHigherResidualType) :
    T ∈ (if side then (armHigherPivotTypes D M u x armHigherEmptyPivot).1
      else (armHigherPivotTypes D M u x armHigherEmptyPivot).2) ↔
      T.border = false ∧ T.cell ∈ armHigherResidueCells D M u x ∧
        T.period < ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1 ∧
        uaPres M x T.cell T.parity T.period side = true := by
  rw [ua_types_eq]
  constructor
  · intro h
    obtain ⟨I, hI, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    obtain ⟨hjN, hP⟩ := List.mem_filter.mp hj
    exact ⟨rfl, hI, List.mem_range.mp hjN, hP⟩
  · rintro ⟨hb, hI, hj, hP⟩
    refine List.mem_flatMap.mpr ⟨T.cell, hI, List.mem_flatMap.mpr ⟨T.parity, ?_,
      List.mem_map.mpr ⟨T.period, List.mem_filter.mpr ⟨List.mem_range.mpr hj, hP⟩, ?_⟩⟩⟩
    · cases T.parity <;> simp
    · cases T
      simp only at hb
      subst hb
      rfl

private theorem ua_rowParity_not (j : ℕ) (b : Bool) :
    armHigherRowParity j (!b) = !armHigherRowParity j b := by
  cases b <;> simp only [armHigherRowParity, Bool.not_false, Bool.not_true, ite_true, ite_false] <;>
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Nat.add_mod, h]

private theorem ua_pres_flip (M : TranslatedArmMode) (x : ℚ) (I : ArmHigherResidueCell)
    (b : Bool) (j : ℕ) : uaPres M x I (!b) j false = uaPres M x I b j true := by
  unfold uaPres
  rw [ua_rowParity_not]
  cases armHigherRowParity j b <;> simp

/-- Column role of the same label with the opposite parity. -/
private def uaFlip (T : ArmHigherResidualType) : ArmHigherResidualType :=
  ⟨T.cell, !T.parity, T.period, T.border⟩

private theorem uaFlip_flip (T : ArmHigherResidualType) : uaFlip (uaFlip T) = T := by
  cases T; simp [uaFlip]

private theorem ua_flip_iff (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (T : ArmHigherResidualType) :
    T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1 ↔
      uaFlip T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).2 := by
  have h1 := ua_mem D M u x true T
  have h2 := ua_mem D M u x false (uaFlip T)
  simp only [ite_true] at h1
  simp only [Bool.false_eq_true, ite_false] at h2
  rw [h1, h2]
  simp only [uaFlip, ua_pres_flip]

private theorem ua_cols_perm (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) :
    ((armHigherPivotTypes D M u x armHigherEmptyPivot).2).Perm
      ((armHigherPivotTypes D M u x armHigherEmptyPivot).1.map uaFlip) := by
  have hR := armHigherPivotTypes_nodup D M u x armHigherEmptyPivot true
  have hC := armHigherPivotTypes_nodup D M u x armHigherEmptyPivot false
  simp only [ite_true] at hR
  simp only [Bool.false_eq_true, ite_false] at hC
  have hinj : Function.Injective uaFlip := (Function.Involutive.injective uaFlip_flip)
  refine (List.perm_ext_iff_of_nodup hC (hR.map hinj)).mpr ?_
  intro U
  rw [List.mem_map]
  constructor
  · intro h
    refine ⟨uaFlip U, ?_, uaFlip_flip U⟩
    rw [ua_flip_iff, uaFlip_flip]
    exact h
  · rintro ⟨T, hT, rfl⟩
    exact (ua_flip_iff D M u x T).mp hT

/-! ### Grouping a type list by residue cell -/

private theorem ua_sum_ite (cs : List ArmHigherResidueCell) (hnd : cs.Nodup)
    (a : ArmHigherResidueCell) (c : ℚ) (ha : a ∈ cs) :
    (cs.map fun I => if a == I then c else 0).sum = c := by
  induction cs with
  | nil => simp at ha
  | cons I cs ih =>
    obtain ⟨hI, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [beq_iff_eq] at ih ⊢
    by_cases h : a = I
    · subst h
      have hz : (cs.map fun J => if a = J then c else (0 : ℚ)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hy
        have : a ≠ J := fun hh => hI (hh ▸ hJ)
        simp [this]
      simp [hz]
    · have ha' : a ∈ cs := by
        rcases List.mem_cons.mp ha with h' | h'
        · exact absurd h' h
        · exact h'
      have := ih hnd' ha'
      simp [h, this]

private theorem ua_group (cs : List ArmHigherResidueCell) (hnd : cs.Nodup)
    (Ψ : ArmHigherResidualType → ℚ) (R : List ArmHigherResidualType)
    (hR : ∀ T ∈ R, T.cell ∈ cs) :
    (R.map Ψ).sum = (cs.map fun I => ((R.filter fun T => T.cell == I).map Ψ).sum).sum := by
  induction R with
  | nil => simp
  | cons T R ih =>
    have hT : T.cell ∈ cs := hR T (List.mem_cons_self ..)
    have ih' := ih (fun S hS => hR S (List.mem_cons_of_mem _ hS))
    have hpt : ∀ I : ArmHigherResidueCell,
        (((T :: R).filter fun S => S.cell == I).map Ψ).sum =
          (if T.cell == I then Ψ T else 0) + ((R.filter fun S => S.cell == I).map Ψ).sum := by
      intro I
      by_cases h : T.cell == I <;> simp [List.filter_cons, h]
    simp only [hpt]
    rw [List.sum_map_add, ua_sum_ite cs hnd T.cell (Ψ T) hT, List.map_cons, List.sum_cons, ih']

private theorem ua_cell_split (R : List ArmHigherResidualType)
    (hb : ∀ T ∈ R, T.border = false) (I : ArmHigherResidueCell)
    (Ψ : ArmHigherResidualType → ℚ) :
    ((R.filter fun T => T.cell == I).map Ψ).sum =
      (((R.filter fun T => T.cell == I && !T.parity).map (·.period)).map
          fun j => Ψ ⟨I, false, j, false⟩).sum +
        (((R.filter fun T => T.cell == I && T.parity).map (·.period)).map
          fun j => Ψ ⟨I, true, j, false⟩).sum := by
  induction R with
  | nil => simp
  | cons T R ih =>
    have ih' := ih (fun S hS => hb S (List.mem_cons_of_mem _ hS))
    have hTb := hb T (List.mem_cons_self ..)
    obtain ⟨c, b, j, br⟩ := T
    simp only at hTb
    subst hTb
    by_cases hc : c = I
    · subst hc
      cases b <;> simp [List.filter_cons, ih'] <;> ring
    · simp [List.filter_cons, hc, ih']

private theorem ua_sum_get (xs : List ArmHigherResidualType) (f : ArmHigherResidualType → ℚ) :
    ∑ a : Fin xs.length, f (xs.get a) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    show ∑ a : Fin (xs.length + 1), f ((x :: xs).get a) = _
    rw [Fin.sum_univ_succ]
    simp [ih]


/-! ### Cells of the paper, read from the native empty-pivot types -/

private def uaRec (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (I : ArmHigherResidueCell) : LownerArmClosedUnitCell :=
  let rows := (armHigherPivotTypes D M u x armHigherEmptyPivot).1
  ⟨LownerArmClosedLine.zero,
    (rows.filter fun T => T.cell == I && !T.parity).map (·.period),
    (rows.filter fun T => T.cell == I && T.parity).map (·.period)⟩

private theorem ua_cells_eq (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ) :
    armHigherUnitCells D M u x = (armHigherResidueCells D M u x).map fun I =>
      ((I.hi - I.lo) / 2, uaRec D M u x I) := rfl

private theorem ua_rows_info (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (T : ArmHigherResidualType) (hT : T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1) :
    T.border = false ∧ T.cell ∈ armHigherResidueCells D M u x := by
  have h := (ua_mem D M u x true T).mp (by simpa using hT)
  exact ⟨h.1, h.2.1⟩

private theorem ua_cols_info (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (T : ArmHigherResidualType) (hT : T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).2) :
    T.border = false ∧ T.cell ∈ armHigherResidueCells D M u x := by
  have h := (ua_mem D M u x false T).mp (by simpa using hT)
  exact ⟨h.1, h.2.1⟩

private theorem ua_period_mem (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (T : ArmHigherResidualType) (hT : T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1) :
    T.period ∈ unitSidePeriods (uaRec D M u x T.cell) T.parity := by
  cases hp : T.parity
  · simp only [unitSidePeriods, uaRec, Bool.false_eq_true, ite_false]
    exact List.mem_map.mpr ⟨T, List.mem_filter.mpr ⟨hT, by simp [hp]⟩, rfl⟩
  · simp only [unitSidePeriods, uaRec, ite_true]
    exact List.mem_map.mpr ⟨T, List.mem_filter.mpr ⟨hT, by simp [hp]⟩, rfl⟩

private theorem ua_nodup_period (R : List ArmHigherResidualType) (hR : R.Nodup)
    (hb : ∀ T ∈ R, T.border = false) (P : ArmHigherResidualType → Bool)
    (hP : ∀ T T', P T = true → P T' = true → T.cell = T'.cell ∧ T.parity = T'.parity) :
    ((R.filter P).map (·.period)).Nodup := by
  apply List.Nodup.map_on _ (hR.filter P)
  intro T hT T' hT' he
  obtain ⟨hT1, hT2⟩ := List.mem_filter.mp hT
  obtain ⟨hT1', hT2'⟩ := List.mem_filter.mp hT'
  have h1 := hb T hT1
  have h2 := hb T' hT1'
  obtain ⟨hc, hpar⟩ := hP T T' hT2 hT2'
  cases T
  cases T'
  simp only at h1 h2 hc hpar he
  subst h1 h2 hc hpar he
  rfl

private theorem ua_rec_nodup (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (I : ArmHigherResidueCell) :
    (uaRec D M u x I).left.Nodup ∧ (uaRec D M u x I).right.Nodup := by
  have hR := armHigherPivotTypes_nodup D M u x armHigherEmptyPivot true
  simp only [ite_true] at hR
  have hb : ∀ T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1, T.border = false :=
    fun T hT => (ua_rows_info D M u x T hT).1
  constructor
  · refine ua_nodup_period _ hR hb _ ?_
    intro T T' h h'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h h'
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  · refine ua_nodup_period _ hR hb _ ?_
    intro T T' h h'
    simp only [Bool.and_eq_true, beq_iff_eq] at h h'
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩

/-! ### Classification glue -/

private def uaSide (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (isRow : Bool) : List ArmHigherResidualType :=
  if isRow then (armHigherPivotTypes D M u x armHigherEmptyPivot).1
  else (armHigherPivotTypes D M u x armHigherEmptyPivot).2

private theorem ua_info (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (deleted : List ℕ) (p : ℕ) (hn : 0 < n) (hp : 0 < p) (isRow : Bool) (l : ℕ × Bool)
    (a : Fin (uaSide D M (p % armConductor D) ((p : ℚ) / n) isRow).length)
    (h : armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot isRow l = some a) :
    ∃ ω : ℤ, 0 ≤ ω ∧ ω < p ∧
      (n : ℚ) * ((uaSide D M (p % armConductor D) ((p : ℚ) / n) isRow).get a).cell.lo ≤ ω ∧
      (ω : ℚ) < n * ((uaSide D M (p % armConductor D) ((p : ℚ) / n) isRow).get a).cell.hi ∧
      (ω + n + armModeMoveAt M n 1) % 2 =
        (if ((uaSide D M (p % armConductor D) ((p : ℚ) / n) isRow).get a).parity
          then 1 else 0) ∧
      (l.1 : ℤ) = p * ((uaSide D M (p % armConductor D) ((p : ℚ) / n) isRow).get a).period + ω := by
  have h1 := (armHigherPivotTypeIndex_iff D M n deleted p armHigherEmptyPivot isRow l a hn hp).mp h
  obtain ⟨-, -, hlab⟩ := h1
  obtain ⟨ω, hω0, hωp, hl, hh, hpar, he⟩ :=
    (armHigher_type_labels_mem M n p
      ((uaSide D M (p % armConductor D) ((p : ℚ) / n) isRow).get a)
      ((l.1 : ℤ) - armModeMoveAt M n 1)).mp hlab
  exact ⟨ω, hω0, hωp, hl, hh, hpar, by linarith⟩

private theorem ua_cell_eq (D : TranslatedArmDesign) (M : TranslatedArmMode) (u n p : ℕ)
    (hn : 0 < n) (hp : 0 < p) (T U : ArmHigherResidualType)
    (hT : T.cell ∈ armHigherResidueCells D M u ((p : ℚ) / n))
    (hU : U.cell ∈ armHigherResidueCells D M u ((p : ℚ) / n)) (ω : ℤ)
    (hl : (n : ℚ) * T.cell.lo ≤ ω) (hh : (ω : ℚ) < n * T.cell.hi)
    (hl' : (n : ℚ) * U.cell.lo ≤ ω) (hh' : (ω : ℚ) < n * U.cell.hi) : T.cell = U.cell := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) hnq
  have hs := armHigherFoldCuts_pairwise (armHigherResidueCuts D M ((p : ℚ) / n))
    [0, (p : ℚ) / n] (by simpa using hx)
  rw [armHigherResidueCells, if_neg (not_le.mpr hx)] at hT hU
  exact pivotCount_cells_overlap hs hT hU ((ω : ℚ) / n)
    ((le_div_iff₀ hnq).mpr (by simpa [mul_comm] using hl))
    ((div_lt_iff₀ hnq).mpr (by simpa [mul_comm] using hh))
    ((le_div_iff₀ hnq).mpr (by simpa [mul_comm] using hl'))
    ((div_lt_iff₀ hnq).mpr (by simpa [mul_comm] using hh'))

private theorem ua_getD_map (l : List ArmHigherResidualType) (f : ArmHigherResidualType → ℕ)
    (a : Fin l.length) : (l.map f).getD a.val 0 = f (l.get a) := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-! ### Row and column weights -/

private def uaRho (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ) (T : ArmHigherResidualType) : ℕ :=
  pot (uaRec D M u x T.cell) T.parity T.period / 2

private def uaKappa (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ) (T : ArmHigherResidualType) : ℕ :=
  (pot (uaRec D M u x T.cell) (!T.parity) T.period + 1) / 2

private noncomputable def uaRowW (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ) (t : ℤ) : ℕ :=
  ((armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot true
      (t.toNat + armModeMoveAt M n 1, false)).map fun j =>
    ((uaSide D M (p % armConductor D) ((p : ℚ) / n) true).map
      (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot)).getD j.val 0).getD
    (armHigherOrder D + 1)

private noncomputable def uaColW (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ) (t : ℤ) : ℕ :=
  ((armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot false
      (t.toNat + armModeMoveAt M n 1, false)).map fun j =>
    ((uaSide D M (p % armConductor D) ((p : ℚ) / n) false).map
      (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot)).getD j.val 0).getD
    (armHigherOrder D + 1)


private theorem ua_cover (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (hn : 0 < n) (hp2 : 2 ≤ p) (deleted : List ℕ)
    (hUnit : ∀ a ∈ D.collectedTerms, a.1 = 1)
    (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ)
    (hcov : ∀ (w j k : ℕ) (c d : LownerArmClosedUnitCell) (left right congruent : Bool),
      j ∈ unitSidePeriods c left → k ∈ unitSidePeriods d right →
      w ≤ (if j = 0 ∧ k = 0 then 0 else if congruent then armHigherOrder D + 1
        else if j = k then 0 else armHigherOrder D) →
      (congruent = true → d = c ∧ right = !left) →
      w ≤ pot c left j / 2 + (pot d right k + 1) / 2)
    (t u : ℤ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u ≤
        uaRowW D M n deleted p pot t + uaColW D M n deleted p pot u := by
  classical
  have hp0 : 0 < p := by omega
  have hc := native_unit_cost_bound D M n p t u ht hu hp2 hUnit
  have hle : (if (t.toNat + armModeMoveAt M n 1) / p = 0 ∧
        (u.toNat + armModeMoveAt M n 1) / p = 0 then 0
      else if t % (p : ℤ) = u % (p : ℤ) then armHigherOrder D + 1
      else if (t.toNat + armModeMoveAt M n 1) / p = (u.toNat + armModeMoveAt M n 1) / p then 0
      else armHigherOrder D) ≤ armHigherOrder D + 1 := by
    split_ifs <;> omega
  have hcle := hc.trans hle
  unfold uaRowW uaColW
  rcases hr : armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot true
    (t.toNat + armModeMoveAt M n 1, false) with _ | a
  · simp only [Option.map_none, Option.getD_none]
    omega
  rcases hs : armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot false
    (u.toNat + armModeMoveAt M n 1, false) with _ | b
  · simp only [Option.map_none, Option.getD_none]
    omega
  simp only [Option.map_some, Option.getD_some]
  obtain ⟨ωa, ha0, hap, hal, hah, hpara, hla⟩ := ua_info D M n deleted p hn hp0 true _ a hr
  obtain ⟨ωb, hb0, hbp, hbl, hbh, hparb, hlb⟩ := ua_info D M n deleted p hn hp0 false _ b hs
  have hTmem := List.get_mem (uaSide D M (p % armConductor D) ((p : ℚ) / n) true) a
  have hUmem := List.get_mem (uaSide D M (p % armConductor D) ((p : ℚ) / n) false) b
  have e1 := ua_getD_map ((uaSide D M (p % armConductor D) ((p : ℚ) / n) true))
    (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot) a
  have e2 := ua_getD_map ((uaSide D M (p % armConductor D) ((p : ℚ) / n) false))
    (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot) b
  rw [e1, e2]
  generalize (uaSide D M (p % armConductor D) ((p : ℚ) / n) true).get a = T at *
  generalize (uaSide D M (p % armConductor D) ((p : ℚ) / n) false).get b = U at *
  have hTrow : T ∈ (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
      armHigherEmptyPivot).1 := by simpa [uaSide] using hTmem
  have hUcol : U ∈ (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
      armHigherEmptyPivot).2 := by simpa [uaSide] using hUmem
  have hTcell := (ua_rows_info D M _ _ T hTrow).2
  have hUcell := (ua_cols_info D M _ _ U hUcol).2
  have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
  have hu' : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  simp only at hla hlb
  push_cast at hla hlb
  have hWa : (t.toNat + armModeMoveAt M n 1) / p = T.period := by
    have hW : t.toNat + armModeMoveAt M n 1 = p * T.period + ωa.toNat := by omega
    rw [hW, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega : ωa.toNat < p)]
    simp
  have hWb : (u.toNat + armModeMoveAt M n 1) / p = U.period := by
    have hW : u.toNat + armModeMoveAt M n 1 = p * U.period + ωb.toNat := by omega
    rw [hW, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega : ωb.toNat < p)]
    simp
  rw [hWa, hWb] at hc
  have hcongr : t % (p : ℤ) = u % (p : ℤ) → ωa = ωb := by
    intro h
    have hd : (p : ℤ) ∣ u - t := Int.modEq_iff_dvd.mp h
    obtain ⟨c, hc'⟩ := hd
    have hx : (p : ℤ) ∣ ωb - ωa := ⟨c - ((U.period : ℤ) - T.period), by
      rw [mul_sub, mul_sub]; linarith⟩
    have h0 : ωb - ωa = 0 := Int.eq_zero_of_abs_lt_dvd hx (by
      rw [abs_lt]; constructor <;> linarith)
    omega
  have hsame : decide (t % (p : ℤ) = u % (p : ℤ)) = true →
      uaRec D M (p % armConductor D) ((p : ℚ) / n) U.cell =
        uaRec D M (p % armConductor D) ((p : ℚ) / n) T.cell ∧ (!U.parity) = !T.parity := by
    intro hd
    have hω := hcongr (of_decide_eq_true hd)
    subst hω
    have hcell := ua_cell_eq D M (p % armConductor D) n p hn hp0 T U hTcell hUcell ωa
      hal hah hbl hbh
    have hpar : T.parity = U.parity := by
      have e1 := hpara
      have e2 := hparb
      cases h1 : T.parity <;> cases h2 : U.parity <;>
        simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false] at e1 e2 <;>
        first | rfl | omega
    exact ⟨by rw [hcell], by rw [hpar]⟩
  have hj := ua_period_mem D M (p % armConductor D) ((p : ℚ) / n) T hTrow
  have hk : U.period ∈ unitSidePeriods (uaRec D M (p % armConductor D) ((p : ℚ) / n) U.cell)
      (!U.parity) := by
    have hf : uaFlip U ∈ (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).1 :=
      (ua_flip_iff D M _ _ (uaFlip U)).mpr (by rw [uaFlip_flip]; exact hUcol)
    exact ua_period_mem D M (p % armConductor D) ((p : ℚ) / n) (uaFlip U) hf
  have hmain := hcov _ T.period U.period
    (uaRec D M (p % armConductor D) ((p : ℚ) / n) T.cell)
    (uaRec D M (p % armConductor D) ((p : ℚ) / n) U.cell) T.parity (!U.parity)
    (decide (t % (p : ℤ) = u % (p : ℤ))) hj hk
    (by simpa only [decide_eq_true_eq] using hc) hsame
  unfold uaRho uaKappa
  exact hmain

private noncomputable def uaLsum (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x : ℚ) (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ) : ℚ :=
  ((armHigherResidueCells D M u x).map fun I =>
    ((I.hi - I.lo) / 2) *
      ((((uaRec D M u x I).left.map (pot (uaRec D M u x I) false)).sum +
        ((uaRec D M u x I).right.map (pot (uaRec D M u x I) true)).sum : ℕ) : ℚ)).sum

private theorem ua_sum_cast (m : ℚ) (l : List ℕ) (f : ℕ → ℕ) :
    (l.map fun j => m * (f j : ℚ)).sum = m * (((l.map f).sum : ℕ) : ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

private theorem ua_total (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ) :
    (((armHigherPivotTypes D M u x armHigherEmptyPivot).1).map fun T =>
        armHigherTypeMass T * (uaRho D M u x pot T : ℚ)).sum +
      (((armHigherPivotTypes D M u x armHigherEmptyPivot).2).map fun T =>
        armHigherTypeMass T * (uaKappa D M u x pot T : ℚ)).sum = uaLsum D M u x pot := by
  classical
  have hperm := (ua_cols_perm D M u x).map
    (fun T : ArmHigherResidualType => armHigherTypeMass T * (uaKappa D M u x pot T : ℚ))
  rw [hperm.sum_eq, List.map_map]
  have hflip : ∀ T : ArmHigherResidualType,
      ((fun T : ArmHigherResidualType => armHigherTypeMass T * (uaKappa D M u x pot T : ℚ)) ∘
        uaFlip) T =
      armHigherTypeMass T *
        (((pot (uaRec D M u x T.cell) T.parity T.period + 1) / 2 : ℕ) : ℚ) := by
    intro T
    simp [uaFlip, uaKappa, armHigherTypeMass]
  rw [List.map_congr_left (fun T _ => hflip T), ← List.sum_map_add]
  have h3 : ∀ T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1,
      armHigherTypeMass T * (uaRho D M u x pot T : ℚ) +
        armHigherTypeMass T *
          (((pot (uaRec D M u x T.cell) T.parity T.period + 1) / 2 : ℕ) : ℚ) =
      armHigherTypeMass T * (pot (uaRec D M u x T.cell) T.parity T.period : ℚ) := by
    intro T _
    rw [← mul_add]
    congr 1
    exact_mod_cast unitRounded_cost (pot (uaRec D M u x T.cell) T.parity T.period)
  rw [List.map_congr_left h3]
  have hb : ∀ T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1, T.border = false :=
    fun T hT => (ua_rows_info D M u x T hT).1
  have hcell : ∀ T ∈ (armHigherPivotTypes D M u x armHigherEmptyPivot).1,
      T.cell ∈ armHigherResidueCells D M u x := fun T hT => (ua_rows_info D M u x T hT).2
  rw [ua_group _ (armHigherResidueCells_nodup D M u x) _ _ hcell]
  unfold uaLsum
  congr 1
  apply List.map_congr_left
  intro I _
  rw [ua_cell_split _ hb I]
  have el : ((armHigherPivotTypes D M u x armHigherEmptyPivot).1.filter
      fun T => T.cell == I && !T.parity).map (·.period) = (uaRec D M u x I).left := rfl
  have er : ((armHigherPivotTypes D M u x armHigherEmptyPivot).1.filter
      fun T => T.cell == I && T.parity).map (·.period) = (uaRec D M u x I).right := rfl
  rw [el, er]
  have hl : ((uaRec D M u x I).left.map fun j =>
      armHigherTypeMass (ArmHigherResidualType.mk I false j false) *
        (pot (uaRec D M u x (ArmHigherResidualType.mk I false j false).cell) (ArmHigherResidualType.mk I false j false).parity
          (ArmHigherResidualType.mk I false j false).period : ℚ)) =
      (uaRec D M u x I).left.map fun j =>
        ((I.hi - I.lo) / 2) * (pot (uaRec D M u x I) false j : ℚ) := rfl
  have hr : ((uaRec D M u x I).right.map fun j =>
      armHigherTypeMass (ArmHigherResidualType.mk I true j false) *
        (pot (uaRec D M u x (ArmHigherResidualType.mk I true j false).cell) (ArmHigherResidualType.mk I true j false).parity
          (ArmHigherResidualType.mk I true j false).period : ℚ)) =
      (uaRec D M u x I).right.map fun j =>
        ((I.hi - I.lo) / 2) * (pot (uaRec D M u x I) true j : ℚ) := rfl
  rw [hl, hr, ua_sum_cast, ua_sum_cast]
  push_cast
  ring


/-! ### The core: any covering potential gives the native bound -/

private theorem ua_core (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) (n p : ℕ) [Fact p.Prime] (hn : 0 < n) (deleted : List ℕ)
    (hdel : deleted.length ≤ D.depth) (hvalid : ∀ t ∈ deleted, t < n) (hpodd : p % 2 = 1)
    (hUnit : ∀ a ∈ D.collectedTerms, a.1 = 1)
    (hUnits : ∀ a ∈ lownerActiveTerms (armNativePolarSource D),
      ¬p ∣ a.1.den ∧ ¬p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den)
    (hLarge : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2)
    (hBulk : (armNativeFrame D M n deleted (betaGaussX p)).BulkRange p)
    (hphys : ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / ((p : ℚ) / n)⌋₊ + 1 ≤
      armHigherPivotPeriodBound M)
    (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ)
    (hb : ∀ c s j, pot c s j ≤ 2 * (armHigherOrder D + 1))
    (hcov : ∀ (w j k : ℕ) (c d : LownerArmClosedUnitCell) (left right congruent : Bool),
      j ∈ unitSidePeriods c left → k ∈ unitSidePeriods d right →
      w ≤ (if j = 0 ∧ k = 0 then 0 else if congruent then armHigherOrder D + 1
        else if j = k then 0 else armHigherOrder D) →
      (congruent = true → d = c ∧ right = !left) →
      w ≤ pot c left j / 2 + (pot d right k + 1) / 2) :
    ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      -(n : ℝ) * (uaLsum D M (p % armConductor D) ((p : ℚ) / n) pot : ℝ) -
        (armHigherPivotDebit D M : ℝ) ≤ w := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hnat := translatedUnitAssignment_native_of_cover D hD M hM n p hn deleted hUnits hLarge
    hBulk (uaRowW D M n deleted p pot) (uaColW D M n deleted p pot)
    (fun i j => ua_cover D M n p hn hp2 deleted hUnit pot hcov _ _
      (native_node_bounds D M n deleted (betaGaussX p)
        ((armNativeFrame D M n deleted (betaGaussX p)).xs_mem_nodes i)).1
      (native_node_bounds D M n deleted (betaGaussX p)
        ((armNativeFrame D M n deleted (betaGaussX p)).ys_mem_nodes j)).1)
  refine ⟨-((((∑ i, uaRowW D M n deleted p pot
      ((armNativeFrame D M n deleted (betaGaussX p)).xs i)) +
    (∑ j, uaColW D M n deleted p pot
      ((armNativeFrame D M n deleted (betaGaussX p)).ys j)) : ℕ) : ℤ)), hnat, ?_⟩
  have hUr : ∀ a : Fin ((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
      armHigherEmptyPivot).1).length,
      (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).1).map
          (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot)).getD a.val 0 ≤
        armHigherOrder D + 1 := by
    intro a
    rw [ua_getD_map]
    unfold uaRho
    have := hb (uaRec D M (p % armConductor D) ((p : ℚ) / n) (List.get _ a).cell)
      (List.get _ a).parity (List.get _ a).period
    omega
  have hUc : ∀ a : Fin ((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
      armHigherEmptyPivot).2).length,
      (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).2).map
          (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot)).getD a.val 0 ≤
        armHigherOrder D + 1 := by
    intro a
    rw [ua_getD_map]
    unfold uaKappa
    have := hb (uaRec D M (p % armConductor D) ((p : ℚ) / n) (List.get _ a).cell)
      (!(List.get _ a).parity) (List.get _ a).period
    omega
  have hCount := unitAssignment_count_both D hD M hM n p deleted armHigherEmptyPivot
    (armHigherPivotPeriodBound M) hn hp hpodd hdel hvalid hphys (by simp [armHigherEmptyPivot])
    (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).1).map (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot))
    (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).2).map (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot))
    hUr hUc
  have hPR := unitPhysical_sum D M n p deleted armHigherEmptyPivot true rfl rfl
    (fun l : ℕ × Bool => ((((armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot
      true l).map fun j => (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).1).map
          (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot)).getD j.val 0).getD
            (armHigherOrder D + 1) : ℕ) : ℝ))
  have hPC := unitPhysical_sum D M n p deleted armHigherEmptyPivot false rfl rfl
    (fun l : ℕ × Bool => ((((armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot
      false l).map fun j => (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n)
        armHigherEmptyPivot).2).map
          (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot)).getD j.val 0).getD
            (armHigherOrder D + 1) : ℕ) : ℝ))
  have hSR : (∑ a : Fin ((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).1).length,
      (armHigherTypeMass (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).1).get a) : ℝ) *
        ((((((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).1).map (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot)).getD a.val 0 : ℕ)) : ℝ)) =
      (((((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).1).map fun T =>
          armHigherTypeMass T * (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot T : ℚ)).sum : ℚ) : ℝ) := by
    rw [← ua_sum_get, Rat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ua_getD_map]
    push_cast
    rfl
  have hSC : (∑ a : Fin ((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).2).length,
      (armHigherTypeMass (((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).2).get a) : ℝ) *
        ((((((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).2).map (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot)).getD a.val 0 : ℕ)) : ℝ)) =
      (((((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).2).map fun T =>
          armHigherTypeMass T * (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot T : ℚ)).sum : ℚ) : ℝ) := by
    rw [← ua_sum_get, Rat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ua_getD_map]
    push_cast
    rfl
  have htot := ua_total D M (p % armConductor D) ((p : ℚ) / n) pot
  have htotR : (((((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).1).map fun T =>
          armHigherTypeMass T * (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot T : ℚ)).sum : ℚ) : ℝ) +
      (((((armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).2).map fun T =>
          armHigherTypeMass T * (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot T : ℚ)).sum : ℚ) : ℝ) =
      (uaLsum D M (p % armConductor D) ((p : ℚ) / n) pot : ℝ) := by
    rw [← Rat.cast_add, htot]
  rw [hSR, hSC, htotR] at hCount
  have hdebit : armHigherPivotCountDebit D M (armHigherPivotPeriodBound M) =
      armHigherPivotDebit D M := rfl
  rw [hdebit] at hCount
  simp only [Finset.sum_neg_distrib] at hCount
  dsimp only at hPR hPC
  have hA : (∑ x : Fin (armHigherBorderedLabels D M n deleted p armHigherEmptyPivot true).length,
      ((armHigherPivotCountPotential (armHigherOrder D + 1)
        (List.map (uaRho D M (p % armConductor D) ((p : ℚ) / n) pot) (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).1)
        (fun i : Fin (armHigherBorderedLabels D M n deleted p armHigherEmptyPivot true).length => armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot true
          ((armHigherBorderedLabels D M n deleted p armHigherEmptyPivot true).getD i.val
            (0, false))) x : ℕ) : ℝ)) =
      ∑ i, ((uaRowW D M n deleted p pot
        ((armNativeFrame D M n deleted (betaGaussX p)).xs i) : ℕ) : ℝ) := hPR
  have hB : (∑ x : Fin (armHigherBorderedLabels D M n deleted p armHigherEmptyPivot false).length,
      ((armHigherPivotCountPotential (armHigherOrder D + 1)
        (List.map (uaKappa D M (p % armConductor D) ((p : ℚ) / n) pot) (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) armHigherEmptyPivot).2)
        (fun i : Fin (armHigherBorderedLabels D M n deleted p armHigherEmptyPivot false).length => armHigherBorderedTypeIndex D M n deleted p armHigherEmptyPivot false
          ((armHigherBorderedLabels D M n deleted p armHigherEmptyPivot false).getD i.val
            (0, false))) x : ℕ) : ℝ)) =
      ∑ i, ((uaColW D M n deleted p pot
        ((armNativeFrame D M n deleted (betaGaussX p)).ys i) : ℕ) : ℝ) := hPC
  have hgoal : ((-((((∑ i, uaRowW D M n deleted p pot
      ((armNativeFrame D M n deleted (betaGaussX p)).xs i)) +
    (∑ j, uaColW D M n deleted p pot
      ((armNativeFrame D M n deleted (betaGaussX p)).ys j)) : ℕ) : ℤ)) : ℤ) : ℝ) =
      -((∑ i, ((uaRowW D M n deleted p pot
        ((armNativeFrame D M n deleted (betaGaussX p)).xs i) : ℕ) : ℝ)) +
        (∑ j, ((uaColW D M n deleted p pot
        ((armNativeFrame D M n deleted (betaGaussX p)).ys j) : ℕ) : ℝ))) := by
    push_cast
    ring
  rw [hgoal]
  linarith [hCount, hA, hB]


/-! ### The assigned cost is the paper formula -/

private theorem ua_lin {α : Type} (cs : List α) (m s e : α → ℚ) (H : ℚ) (b : ℚ) :
    (cs.map fun I => m I * (H * s I + b * e I)).sum =
      H * (cs.map fun I => m I * s I).sum + b * (cs.map fun I => m I * e I).sum := by
  induction cs with
  | nil => simp
  | cons I cs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem ua_line_sum {α : Type} (cs : List α) (m s e pr c : α → ℚ) (H δ : ℚ) :
    (cs.map fun I => m I * (H * s I + 2 * e I + δ * (s I - 2 * pr I + 2 * c I))).sum =
      H * (cs.map fun I => m I * s I).sum + 2 * (cs.map fun I => m I * e I).sum +
        δ * ((cs.map fun I => m I * s I).sum - 2 * (cs.map fun I => m I * pr I).sum +
          2 * (cs.map fun I => m I * c I).sum) := by
  induction cs with
  | nil => simp
  | cons I cs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem ua_Lsum_base (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Hn : ℕ) :
    uaLsum D M u x (unitBaselineQ Hn) =
      armHigherUnitPaperBase Hn (armHigherUnitCells D M u x) := by
  unfold uaLsum armHigherUnitPaperBase
  rw [ua_cells_eq]
  simp only [List.map_map, Function.comp_def]
  have hc : ∀ I : ArmHigherResidueCell,
      ((((uaRec D M u x I).left.map (unitBaselineQ Hn (uaRec D M u x I) false)).sum +
        ((uaRec D M u x I).right.map (unitBaselineQ Hn (uaRec D M u x I) true)).sum : ℕ) : ℚ) =
      (Hn : ℚ) * ((uaRec D M u x I).size : ℚ) + 2 * ((uaRec D M u x I).cover 0 : ℚ) := by
    intro I
    rw [unitBaselineQ_cost]
    push_cast
    ring
  simp only [hc]
  exact ua_lin (armHigherResidueCells D M u x) (fun I => (I.hi - I.lo) / 2)
    (fun I => ((uaRec D M u x I).size : ℚ)) (fun I => ((uaRec D M u x I).cover 0 : ℚ)) Hn 2

private theorem ua_Lsum_exc (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (Hn δ t : ℕ) (hδH : δ ≤ Hn) :
    uaLsum D M u x (fun c side j => unitExceptionalQ Hn δ c t side j) =
      armHigherUnitPaperLine Hn (armHigherUnitCells D M u x) t δ := by
  unfold uaLsum armHigherUnitPaperLine
  rw [ua_cells_eq]
  dsimp only
  simp only [List.map_map, Function.comp_def]
  have hc : ∀ I : ArmHigherResidueCell,
      ((((uaRec D M u x I).left.map (unitExceptionalQ Hn δ (uaRec D M u x I) t false)).sum +
        ((uaRec D M u x I).right.map (unitExceptionalQ Hn δ (uaRec D M u x I) t true)).sum :
          ℕ) : ℚ) =
      (Hn : ℚ) * ((uaRec D M u x I).size : ℚ) +
        2 * ((((uaRec D M u x I).periodStats 0 t).unitExtra : ℤ) : ℚ) +
        (δ : ℚ) * (((uaRec D M u x I).size : ℚ) -
          2 * ((((uaRec D M u x I).periodStats 0 t).present : ℕ) : ℚ) +
          2 * (((((uaRec D M u x I).periodStats 0 t).central.toNat : ℕ)) : ℚ)) := by
    intro I
    obtain ⟨hl, hr⟩ := ua_rec_nodup D M u x I
    have h := unitExceptionalQ_cost Hn δ t (uaRec D M u x I) hδH hl hr
    have h2 := congrArg (Int.cast : ℤ → ℚ) h
    rw [Int.cast_natCast] at h2
    rw [h2]
    push_cast
    ring
  simp only [hc]
  exact ua_line_sum (armHigherResidueCells D M u x) (fun I => (I.hi - I.lo) / 2)
    (fun I => ((uaRec D M u x I).size : ℚ))
    (fun I => ((((uaRec D M u x I).periodStats 0 t).unitExtra : ℤ) : ℚ))
    (fun I => ((((uaRec D M u x I).periodStats 0 t).present : ℕ) : ℚ))
    (fun I => (((((uaRec D M u x I).periodStats 0 t).central.toNat : ℕ)) : ℚ)) Hn δ

private theorem ua_fold_attain (f : ℕ → ℚ) (l : List ℕ) (a : ℚ) :
    l.foldl (fun m t => min m (f t)) a = a ∨
      ∃ t ∈ l, l.foldl (fun m t => min m (f t)) a = f t := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rcases ih (min a (f t)) with h | ⟨s, hs, h⟩
    · rcases min_choice a (f t) with h' | h'
      · left
        rw [h, h']
      · right
        exact ⟨t, List.mem_cons_self .., by rw [h, h']⟩
    · right
      exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

/-- **The uneliminated unit assignment law** (Theorem B (i) branch, L3C-R-UNIT-COVER:37-73). -/
theorem translatedUnitAssignment_law (D : TranslatedArmDesign) (hD : D.Covers) :
    TranslatedUnitAssignmentLaw D := by
  classical
  intro M hM
  let A := (armNativePolarParams D M 1).heightFactor (armNativePolarSource D)
  let Hh := lownerLambdaArithmeticHeight (armNativePolarSource D)
  let C := armModePrimeEnd D M + A + Hh + 3
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨0, (C : ℝ) ^ 2, by positivity, ?_⟩
  intro k p _
  dsimp only
  intro hn hLarge _ _ _ deleted hdel hvalid hGuard
  have hu : ((p : ZMod (armConductor D)).val) = p % armConductor D := ZMod.val_natCast (armConductor D) p
  rw [hu] at hGuard ⊢
  generalize armScale D k = n at hn hLarge hvalid hGuard ⊢
  have hp : p.Prime := Fact.out
  have hNat : C ^ 2 * n < p ^ 2 := by exact_mod_cast hLarge
  have hCp : C < p := by
    have hle := Nat.le_mul_of_pos_right (C ^ 2) hn
    nlinarith
  have hHp : Hh < p := (show Hh ≤ C by dsimp [C]; omega).trans_lt hCp
  have hA : A ≤ C ^ 2 := by
    have ha : A ≤ C := by dsimp [C]; omega
    nlinarith
  have hAn : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2 := by
    have he : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) = A := rfl
    rw [he]
    exact (Nat.mul_le_mul_right n hA).trans_lt hNat
  have hEnd : armModePrimeEnd D M ≤ C ^ 2 := by
    have he : armModePrimeEnd D M ≤ C := by dsimp [C]; omega
    nlinarith
  have hSpan : n + 2 * armModeSuffixAt M n < p ^ 2 :=
    (armModeLast_bound D M n).trans_lt ((Nat.mul_le_mul_right n hEnd).trans_lt hNat)
  have hBulk : (armNativeFrame D M n deleted (betaGaussX p)).BulkRange p := by
    intro a ha b hb
    have ha' := native_node_bounds D M n deleted (betaGaussX p) ha
    have hb' := native_node_bounds D M n deleted (betaGaussX p) hb
    have hs : ((n + 2 * armModeSuffixAt M n : ℕ) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hSpan
    have hz : ((a - b).natAbs : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> omega
    exact_mod_cast hz
  have hp2 : p ≠ 2 := by
    have h3 : 3 ≤ C := by dsimp [C]; omega
    omega
  have hpodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  obtain ⟨hSupp, hOnly, hMode, hx0, hxEnd, hCut⟩ := hGuard
  have hUnit := ua_gate_terms D hOnly
  have hH : armHigherOrder D = 2 ∨ armHigherOrder D = 3 := hSupp.1
  have hs := armModeRankSuffix_pos M hMode
  have hlow : armModeRankSuffix M / 9 < (p : ℚ) / n := by
    have h2s : 2 * armModeRankSuffix M ≤ armHigherUnitCutoff D M :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hph := armHigherPhysicalPeriods_le D M hMode hlow
  have hphys : ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / ((p : ℚ) / n)⌋₊ + 1 ≤
      armHigherPivotPeriodBound M := by omega
  have hUnits : ∀ a ∈ lownerActiveTerms (armNativePolarSource D),
      ¬p ∣ a.1.den ∧ ¬p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den :=
    fun _ ha => native_active_units D p hHp ha
  have hcore := fun (pot : LownerArmClosedUnitCell → Bool → ℕ → ℕ)
      (hb : ∀ c s j, pot c s j ≤ 2 * (armHigherOrder D + 1))
      (hcov : ∀ (w j k : ℕ) (c d : LownerArmClosedUnitCell) (left right congruent : Bool),
        j ∈ unitSidePeriods c left → k ∈ unitSidePeriods d right →
        w ≤ (if j = 0 ∧ k = 0 then 0 else if congruent then armHigherOrder D + 1
          else if j = k then 0 else armHigherOrder D) →
        (congruent = true → d = c ∧ right = !left) →
        w ≤ pot c left j / 2 + (pot d right k + 1) / 2) =>
    ua_core D hD M hM n p hn deleted hdel hvalid hpodd hUnit hUnits hAn hBulk hphys pot hb hcov
  have hdeb : (armHigherPivotDebit D M : ℝ) ≤ (armHigherDebit D M : ℝ) := by
    have : armHigherPivotDebit D M ≤ armHigherDebit D M := by
      unfold armHigherDebit
      simp [le_max_iff]
    exact_mod_cast this
  have finish : ∀ (w : ℤ) (L V : ℚ), L = V →
      -(n : ℝ) * (L : ℝ) - (armHigherPivotDebit D M : ℝ) ≤ w →
      -(n : ℝ) * (V : ℝ) - (armHigherDebit D M : ℝ) ≤ w := by
    intro w L V hLV h
    rw [hLV] at h
    linarith
  have hbase : ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      -(n : ℝ) * (armHigherUnitPaperBase (armHigherOrder D)
        (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) : ℝ) -
        (armHigherDebit D M : ℝ) ≤ w := by
    obtain ⟨w, hw, hi⟩ := hcore (unitBaselineQ (armHigherOrder D))
      (fun c s j => (unitBaselineQ_bounds _ c s j).2)
      (fun w j k c d l r cg _ _ hc hs => unitBaseline_rounded_cover _ w j k c d l r cg hc hs)
    exact ⟨w, hw, finish w _ _ (ua_Lsum_base D M _ _ _) hi⟩
  have hexc : ∀ t δ : ℕ, 1 ≤ δ → δ ≤ armHigherOrder D →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
        -(n : ℝ) * (armHigherUnitPaperLine (armHigherOrder D)
          (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t δ : ℝ) -
          (armHigherDebit D M : ℝ) ≤ w := by
    intro t δ hδ hδH
    obtain ⟨w, hw, hi⟩ := hcore (fun c side j => unitExceptionalQ (armHigherOrder D) δ c t side j)
      (fun c s j => (unitExceptionalQ_bounds _ δ c t s j hδ hδH).2)
      (fun w j k c d l r cg hj hk hc hs =>
        unitExceptional_rounded_cover _ δ t w j k c d l r cg hj hk hδ hδH hc hs)
    exact ⟨w, hw, finish w _ _ (ua_Lsum_exc D M _ _ _ δ t hδH) hi⟩
  have hHge : 1 ≤ armHigherOrder D := by omega
  have hch : armHigherUnitPaperCharge D M (p % armConductor D) ((p : ℚ) / n) =
      (List.range (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / ((p : ℚ) / n)⌋₊ +
        1)).foldl
        (fun m t => min m (min
          (armHigherUnitPaperLine (armHigherOrder D)
            (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t 1)
          (armHigherUnitPaperLine (armHigherOrder D)
            (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t (armHigherOrder D))))
        (armHigherUnitPaperBase (armHigherOrder D)
          (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n))) := rfl
  rcases ua_fold_attain (fun t => min
      (armHigherUnitPaperLine (armHigherOrder D)
        (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t 1)
      (armHigherUnitPaperLine (armHigherOrder D)
        (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t (armHigherOrder D)))
    (List.range (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / ((p : ℚ) / n)⌋₊ + 1))
    (armHigherUnitPaperBase (armHigherOrder D)
      (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n))) with h | ⟨t, _, h⟩
  · rw [hch, h]
    exact hbase
  · rw [hch, h]
    rcases min_choice
      (armHigherUnitPaperLine (armHigherOrder D)
        (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t 1)
      (armHigherUnitPaperLine (armHigherOrder D)
        (armHigherUnitCells D M (p % armConductor D) ((p : ℚ) / n)) t (armHigherOrder D))
      with h' | h'
    · simp only [h']
      exact hexc t 1 le_rfl hHge
    · simp only [h']
      exact hexc t _ hHge le_rfl

#print axioms translatedUnitAssignment_law
end CatalanCore.Uniform.Content.Generic.UR
