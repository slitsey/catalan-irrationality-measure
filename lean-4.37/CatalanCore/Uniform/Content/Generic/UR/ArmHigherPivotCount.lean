module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherTypeMass
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherTypeMass
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.ArmResidueError
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherBordered
public import Mathlib.Data.Fintype.BigOperators
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedBorder

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- The exact finite period range used by A2 to enumerate residual roles. -/
def armHigherPivotTypeRange (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (Q : ArmHigherPivotShape) : ℕ :=
  max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
    (Q.principalPeriods + Q.alternatingPeriods)

private theorem pivotCount_insert_length (a : ℚ) (cuts : List ℚ) :
    (armHigherInsertCut a cuts).length ≤ cuts.length + 1 := by
  induction cuts with
  | nil => simp [armHigherInsertCut]
  | cons b bs ih =>
    simp only [armHigherInsertCut]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem pivotCount_fold_length (cuts seed : List ℚ) :
    (cuts.foldr armHigherInsertCut seed).length ≤ cuts.length + seed.length := by
  induction cuts with
  | nil => simp
  | cons a cuts ih =>
    have h := pivotCount_insert_length a (cuts.foldr armHigherInsertCut seed)
    simp only [List.foldr_cons, List.length_cons]
    omega

private theorem pivotCount_consecutive_length (cuts : List ℚ) :
    (armHigherConsecutiveCells cuts).length = cuts.length - 1 := by
  induction cuts with
  | nil => simp [armHigherConsecutiveCells]
  | cons a rest ih =>
    cases rest with
    | nil => simp [armHigherConsecutiveCells]
    | cons b tail =>
      change (⟨a, b⟩ :: armHigherConsecutiveCells (b :: tail)).length =
        (a :: b :: tail).length - 1
      simp only [List.length_cons] at ih ⊢
      omega

/-- At most four interior cut formulas produce at most five residue cells. -/
theorem armHigherResidueCells_length_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : (armHigherResidueCells D M u x).length ≤ 5 := by
  unfold armHigherResidueCells
  split
  · simp
  · rw [pivotCount_consecutive_length]
    have hf := pivotCount_fold_length (armHigherResidueCuts D M x) [0, x]
    have hc := armHigherResidueCuts_length D M x
    simp only [List.length_cons, List.length_nil] at hf
    omega

private theorem pivotCount_flatMap_length {α β : Type*} (xs : List α) (f : α → List β)
    (B : ℕ) (h : ∀ a ∈ xs, (f a).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    calc
      _ ≤ B + xs.length * B := Nat.add_le_add ha ht
      _ = (xs.length + 1) * B := by ring

/-- Each of two relative parities contributes at most two roles per period
in each of at most five residue intervals. No pivot-list membership is used. -/
theorem armHigherPivotTypes_length_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (isRow : Bool) :
    (if isRow then (armHigherPivotTypes D M u x Q).1
     else (armHigherPivotTypes D M u x Q).2).length ≤
      20 * armHigherPivotTypeRange D M x Q := by
  let g := armModeRankMove M 1
  let stop := g + 1 + 2 * armModeRankSuffix M
  let number := armHigherPivotTypeRange D M x Q
  let cellTypes (I : ArmHigherResidueCell) : List ArmHigherResidualType :=
    [false, true].flatMap fun b =>
      let pr := (armHigherPivotPeriods Q b).1
      let pc := (armHigherPivotPeriods Q b).2
      let own := if isRow then pr else pc
      let opposite := if isRow then pc else pr
      (List.range number).flatMap fun (j : ℕ) =>
        let w := (j : ℚ) * x + armHigherCellMid I
        let common := decide (g ≤ w ∧ w < g + 1)
        let suffix := decide (g + 1 ≤ w ∧ w < stop)
        let parity := armHigherRowParity j b
        let here := common || (suffix && parity == isRow)
        let there := common || (suffix && parity != isRow)
        (if here && !(own.contains j) then [⟨I, b, j, false⟩] else []) ++
          (if opposite.contains j && !there then [⟨I, b, j, true⟩] else [])
  have heq : (if isRow then (armHigherPivotTypes D M u x Q).1
      else (armHigherPivotTypes D M u x Q).2) =
      (armHigherResidueCells D M u x).flatMap cellTypes := by
    cases isRow <;> rfl
  have hcell (I : ArmHigherResidueCell) : (cellTypes I).length ≤ 4 * number := by
    have hh : (cellTypes I).length ≤ [false, true].length * (2 * number) := by
      apply pivotCount_flatMap_length
      intro b _
      dsimp only
      apply le_trans (pivotCount_flatMap_length (List.range number) _ 2 ?_) ?_
      · intro j _
        simp only [List.length_append]
        split_ifs <;> simp
      · simp only [List.length_range]
        omega
    simp only [List.length_cons, List.length_nil] at hh
    omega
  rw [heq]
  calc
    _ ≤ (armHigherResidueCells D M u x).length * (4 * number) :=
      pivotCount_flatMap_length _ cellTypes (4 * number) (fun I _ => hcell I)
    _ ≤ 5 * (4 * number) :=
      Nat.mul_le_mul_right _ (armHigherResidueCells_length_le D M u x)
    _ = 20 * armHigherPivotTypeRange D M x Q := by dsimp only [number]; omega

/-- The combined indexed count error, with an explicit common bound on
physical and pivot period ranges. The potentials may be signed. -/
theorem armHigherPivot_weighted_count
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n p u : ℕ) (deleted : List ℕ) (hn : 0 < n) (hp : p.Prime)
    (hdel : deleted.length ≤ D.depth) (hvalid : ∀ t ∈ deleted, t < n)
    (Q : ArmHigherPivotShape) (B H : ℕ)
    (hphysical : ⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) /
      ((p : ℚ) / n)⌋₊ + 1 ≤ B)
    (hpivot : Q.principalPeriods + Q.alternatingPeriods ≤ B)
    (wr : Fin (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.length → ℤ)
    (wc : Fin (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.length → ℤ)
    (hwr : ∀ i, |wr i| ≤ (H : ℤ)) (hwc : ∀ i, |wc i| ≤ (H : ℤ)) :
    |((∑ i, (armHigherResidualTypeCount M n deleted p true
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.get i) : ℝ) * (wr i : ℝ)) +
      (∑ j, (armHigherResidualTypeCount M n deleted p false
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.get j) : ℝ) * (wc j : ℝ))) -
      (n : ℝ) * ((∑ i, (armHigherTypeMass
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.get i) : ℝ) * (wr i : ℝ)) +
      (∑ j, (armHigherTypeMass
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.get j) : ℝ) * (wc j : ℝ)))| ≤
      40 * (B : ℝ) * armHigherResidualCountError D M * H := by
  classical
  have hr := armHigher_residual_type_indexed_count D hD M hM n p u deleted
    hn hp hdel hvalid Q true wr H hwr
  have hc := armHigher_residual_type_indexed_count D hD M hM n p u deleted
    hn hp hdel hvalid Q false wc H hwc
  change |(∑ i, (armHigherResidualTypeCount M n deleted p true
      ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.get i) : ℝ) * (wr i : ℝ)) -
      (n : ℝ) * (∑ i, (armHigherTypeMass
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.get i) : ℝ) * (wr i : ℝ))| ≤
      (armHigherResidualCountError D M : ℝ) *
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.length : ℝ) * H at hr
  change |(∑ j, (armHigherResidualTypeCount M n deleted p false
      ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.get j) : ℝ) * (wc j : ℝ)) -
      (n : ℝ) * (∑ j, (armHigherTypeMass
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.get j) : ℝ) * (wc j : ℝ))| ≤
      (armHigherResidualCountError D M : ℝ) *
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.length : ℝ) * H at hc
  have hrange : armHigherPivotTypeRange D M ((p : ℚ) / n) Q ≤ B :=
    max_le hphysical hpivot
  have hrl := armHigherPivotTypes_length_le D M u ((p : ℚ) / n) Q true
  have hcl := armHigherPivotTypes_length_le D M u ((p : ℚ) / n) Q false
  simp only [if_true, Bool.false_eq_true, if_false] at hrl hcl
  have hrlen : (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.length ≤ 20 * B :=
    hrl.trans (Nat.mul_le_mul_left 20 hrange)
  have hclen : (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.length ≤ 20 * B :=
    hcl.trans (Nat.mul_le_mul_left 20 hrange)
  have hrR : ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.length : ℝ) ≤ 20 * B :=
    by exact_mod_cast hrlen
  have hcR : ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.length : ℝ) ≤ 20 * B :=
    by exact_mod_cast hclen
  have hCH : 0 ≤ (armHigherResidualCountError D M : ℝ) * H :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrbound := mul_le_mul_of_nonneg_right hrR hCH
  have hcbound := mul_le_mul_of_nonneg_right hcR hCH
  have ha := abs_add_le
    ((∑ i, (armHigherResidualTypeCount M n deleted p true
      ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.get i) : ℝ) * (wr i : ℝ)) -
      (n : ℝ) * ∑ i, (armHigherTypeMass
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).1.get i) : ℝ) * (wr i : ℝ))
    ((∑ j, (armHigherResidualTypeCount M n deleted p false
      ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.get j) : ℝ) * (wc j : ℝ)) -
      (n : ℝ) * ∑ j, (armHigherTypeMass
        ((armHigherPivotTypes D M u ((p : ℚ) / n) Q).2.get j) : ℝ) * (wc j : ℝ))
  rw [show ∀ a b c d : ℝ, a + b - (n : ℝ) * (c + d) =
      (a - n * c) + (b - n * d) by intros; ring]
  exact ha.trans (by nlinarith only [hr, hc, hrbound, hcbound])

private theorem pivotCount_map_sum {α : Type*} (ts : List α) (f : α → ℚ) :
    (ts.map f).sum = ∑ i : Fin ts.length, f (ts.get i) := by
  induction ts with
  | nil => simp
  | cons a ts ih => simpa [Fin.sum_univ_succ] using congrArg (fun q => f a + q) ih

private theorem pivotCount_zipWith_sum {α : Type*} (ts : List α) (vs : List ℕ)
    (f : α → ℕ → ℚ) (hlen : vs.length = ts.length) :
    (ts.zipWith f vs).sum = ∑ i : Fin ts.length, f (ts.get i) (vs.getD i.val 0) := by
  induction ts generalizing vs with
  | nil => simp
  | cons a ts ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      have ht : vs.length = ts.length := by simpa using hlen
      simpa [Fin.sum_univ_succ, List.getD_cons_zero, List.getD_cons_succ] using
        congrArg (fun q => f a b + q) (ih vs ht)

private theorem pivotCount_cost_sum (ts : List ArmHigherResidualType) (vs : List ℕ)
    (hlen : vs.length = ts.length) :
    (ts.zipWith (fun t v => armHigherTypeMass t * (v : ℚ)) vs).sum =
      ∑ i : Fin ts.length, armHigherTypeMass (ts.get i) * (vs.getD i.val 0 : ℚ) := by
  induction ts generalizing vs with
  | nil => simp
  | cons a ts ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      have ht : vs.length = ts.length := by simpa using hlen
      simpa [Fin.sum_univ_succ] using
        congrArg (fun q => armHigherTypeMass a * (b : ℚ) + q) (ih vs ht)
/-- A2's list-based charge in the indexed coordinates of the count theorem. -/
theorem armHigherPivotCharge_indexed (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (ur uc : List ℕ)
    (hFeasible : armHigherFeasible D M u x Q ur uc) :
    armHigherPivotCharge D M u x Q ur uc =
      max 0 (((armHigherOrder D : ℚ) + 1) *
        (1 + armModeRankSuffix M - (∑ i, armHigherTypeMass ((armHigherPivotTypes D M u x Q).1.get i))) +
        (∑ i, armHigherTypeMass ((armHigherPivotTypes D M u x Q).1.get i) * (ur.getD i.val 0 : ℚ)) +
        (∑ j, armHigherTypeMass ((armHigherPivotTypes D M u x Q).2.get j) * (uc.getD j.val 0 : ℚ))) := by
  unfold armHigherPivotCharge
  dsimp only
  apply congrArg (max 0)
  apply congrArg₂ (fun a b : ℚ => a + b)
  · apply congrArg₂ (fun a b : ℚ => a + b)
    · rw [pivotCount_map_sum]
    · exact pivotCount_cost_sum _ _ hFeasible.1
  · exact pivotCount_cost_sum _ _ hFeasible.2.1

/-- Feasible indexed potentials lie in the interval used by the signed count. -/
theorem armHigherPivot_potential_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (ur uc : List ℕ)
    (hFeasible : armHigherFeasible D M u x Q ur uc) :
    (∀ i : Fin (armHigherPivotTypes D M u x Q).1.length,
      |((armHigherOrder D + 1 : ℕ) : ℤ) - ur.getD i.val 0| ≤ (armHigherOrder D + 1 : ℕ)) ∧
    (∀ j : Fin (armHigherPivotTypes D M u x Q).2.length,
      |-(uc.getD j.val 0 : ℤ)| ≤ (armHigherOrder D + 1 : ℕ)) := by
  constructor
  · intro i
    have hi : i.val < ur.length := by rw [hFeasible.1]; exact i.isLt
    have hmem : ur.getD i.val 0 ∈ ur := by
      rw [List.getD_eq_getElem ur 0 hi]
      exact List.getElem_mem hi
    have hb := hFeasible.2.2.1 _ hmem
    have hbZ : (ur.getD i.val 0 : ℤ) ≤ (armHigherOrder D + 1 : ℕ) := by exact_mod_cast hb
    rw [abs_of_nonneg (by omega)]
    omega
  · intro j
    have hj : j.val < uc.length := by rw [hFeasible.2.1]; exact j.isLt
    have hmem : uc.getD j.val 0 ∈ uc := by
      rw [List.getD_eq_getElem uc 0 hj]
      exact List.getElem_mem hj
    have hb := hFeasible.2.2.2.1 _ hmem
    simpa only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] using
      (show (uc.getD j.val 0 : ℤ) ≤ (armHigherOrder D + 1 : ℕ) by exact_mod_cast hb)

/-- Exactly the radius-four residue strips used by the native type classifier. -/
noncomputable def armHigherPivotCountBad (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (deleted : List ℕ) : Finset ℤ :=
  armHigherPivotBadResidues D M n p deleted

/-- The existing six-cut margin bound, with admitted deletions. -/
theorem armHigherPivot_bad_card (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (deleted : List ℕ) (hdel : deleted.length ≤ D.depth) :
    (armHigherPivotCountBad D M n p deleted).card ≤ D.depth + 54 := by
  exact (armHigherPivotBadResidues_card D M n p deleted).trans (by omega)
private theorem pivotCount_type_residue_injective (M : TranslatedArmMode)
    (n p : ℕ) (hp : 0 < p) (T : ArmHigherResidualType) :
    Set.InjOn (fun t : ℤ => (t + armModeMoveAt M n 1) % (p : ℤ))
      (armHigherTypeLabels M n p T : Set ℤ) := by
  intro a ha b hb hab
  obtain ⟨ωa, ha0, hap, _, _, _, hea⟩ := (armHigher_type_labels_mem M n p T a).mp ha
  obtain ⟨ωb, hb0, hbp, _, _, _, heb⟩ := (armHigher_type_labels_mem M n p T b).mp hb
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hares : (a + armModeMoveAt M n 1) % (p : ℤ) = ωa := by
    rw [hea]
    have he : (p : ℤ) * T.period + ωa - armModeMoveAt M n 1 + armModeMoveAt M n 1 =
        ωa + (p : ℤ) * T.period := by ring
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha0 hap]
  have hbres : (b + armModeMoveAt M n 1) % (p : ℤ) = ωb := by
    rw [heb]
    have he : (p : ℤ) * T.period + ωb - armModeMoveAt M n 1 + armModeMoveAt M n 1 =
        ωb + (p : ℤ) * T.period := by ring
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb0 hbp]
  change (a + armModeMoveAt M n 1) % (p : ℤ) =
    (b + armModeMoveAt M n 1) % (p : ℤ) at hab
  rw [hares, hbres] at hab
  rw [hea, heb, hab]

private theorem pivotCount_filter_card (raw bad : Finset ℤ) (residue : ℤ → ℤ)
    (hinj : Set.InjOn residue (raw : Set ℤ)) :
    (raw.filter fun t => residue t ∈ bad).card ≤ bad.card := by
  classical
  exact Finset.card_le_card_of_injOn residue
    (fun a ha => (Finset.mem_filter.mp ha).2)
    (hinj.mono (fun a ha => (Finset.mem_filter.mp ha).1))
/-- One fixed period/type has at most one label at each discarded residue. -/
theorem armHigherPivot_type_bad_card (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (hp : 0 < p) (deleted : List ℕ) (hdel : deleted.length ≤ D.depth)
    (T : ArmHigherResidualType) :
    ((armHigherTypeLabels M n p T).filter fun t =>
      (t + armModeMoveAt M n 1) % (p : ℤ) ∈ armHigherPivotCountBad D M n p deleted).card ≤
        D.depth + 54 := by
  classical
  exact (pivotCount_filter_card (armHigherTypeLabels M n p T)
    (armHigherPivotCountBad D M n p deleted)
    (fun t => (t + armModeMoveAt M n 1) % (p : ℤ))
    (pivotCount_type_residue_injective M n p hp T)).trans
      (armHigherPivot_bad_card D M n p deleted hdel)
/-- The existing residual type set after the classifier's radius-four trim. -/
noncomputable def armHigherPivotTypeGoodLabels (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (isRow : Bool) (T : ArmHigherResidualType) : Finset ℤ := by
  classical
  let raw := armHigherTypeLabels M n p T
  let residual := if T.border then raw \ armHigherPhysicalSide M n deleted (!isRow)
    else raw ∩ armHigherPhysicalSide M n deleted isRow
  let bad := raw.filter fun t =>
    (t + armModeMoveAt M n 1) % (p : ℤ) ∈ armHigherPivotCountBad D M n p deleted
  exact residual \ bad

/-- Cardinality of the same trimmed residual type set. -/
noncomputable def armHigherPivotTypeGoodCount (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (isRow : Bool) (T : ArmHigherResidualType) : ℕ :=
  (armHigherPivotTypeGoodLabels D M n deleted p isRow T).card
/-- Trimming at most one label per bad residue preserves the existing mass
estimate with an explicit additional depth-plus-54 debit. -/
theorem armHigherPivot_good_type_count (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n p u : ℕ) (deleted : List ℕ) (hn : 0 < n) (hp : p.Prime)
    (hdel : deleted.length ≤ D.depth) (hvalid : ∀ t ∈ deleted, t < n)
    (Q : ArmHigherPivotShape) (isRow : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2) :
    |(armHigherPivotTypeGoodCount D M n deleted p isRow T : ℝ) -
      (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤
      (armHigherResidualCountError D M : ℝ) + D.depth + 54 := by
  classical
  let raw := armHigherTypeLabels M n p T
  let residual := if T.border then raw \ armHigherPhysicalSide M n deleted (!isRow)
    else raw ∩ armHigherPhysicalSide M n deleted isRow
  let bad := raw.filter fun t =>
    (t + armModeMoveAt M n 1) % (p : ℤ) ∈ armHigherPivotCountBad D M n p deleted
  have hres : residual.card = armHigherResidualTypeCount M n deleted p isRow T := by
    cases h : T.border <;>
      simp [residual, raw, armHigherResidualTypeCount, armHigherPhysicalTypeCount, h]
  have hcount := armHigher_residual_type_count D hD M hM n p u deleted
    hn hp hdel hvalid Q isRow T hT
  have hb : (bad.card : ℝ) ≤ (D.depth : ℝ) + 54 := by
    exact_mod_cast armHigherPivot_type_bad_card D M n p hp.pos deleted hdel T
  have hcard := Finset.card_sdiff_add_card_inter residual bad
  have hi := Finset.card_le_card (Finset.inter_subset_right : residual ∩ bad ⊆ bad)
  have hcardR : ((residual \ bad).card : ℝ) + (residual ∩ bad).card = residual.card :=
    by exact_mod_cast hcard
  have hiR : ((residual ∩ bad).card : ℝ) ≤ bad.card := by exact_mod_cast hi
  have hnI := Nat.cast_nonneg (α := ℝ) (residual ∩ bad).card
  rw [hres] at hcardR
  change |((residual \ bad).card : ℝ) - (n : ℝ) * (armHigherTypeMass T : ℝ)| ≤ _
  obtain ⟨hc0, hc1⟩ := abs_le.mp hcount
  apply abs_le.mpr
  constructor <;> linarith only [hc0, hc1, hcardR, hiR, hb, hnI]

private theorem pivotCount_flatMap_nodup {α β : Type*} (xs : List α) (f : α → List β)
    (project : β → α) (hx : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hp : ∀ a ∈ xs, ∀ b ∈ f a, project b = a) : (xs.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨hf, List.Pairwise.imp_of_mem ?_ hx⟩
  intro a b ha hb hab t hta htb
  exact hab ((hp a ha t hta).symm.trans (hp b hb t htb))

private theorem pivotCount_two_roles_mem (I : ArmHigherResidueCell) (b : Bool)
    (j : ℕ) (ordinary border : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ (if ordinary then [⟨I,b,j,false⟩] else []) ++
      (if border then [⟨I,b,j,true⟩] else [])) :
    T.cell = I ∧ T.parity = b ∧ T.period = j := by
  rcases List.mem_append.mp hT with hT | hT
  · split at hT
    · have he := List.mem_singleton.mp hT
      subst T
      exact ⟨rfl, rfl, rfl⟩
    · simp at hT
  · split at hT
    · have he := List.mem_singleton.mp hT
      subst T
      exact ⟨rfl, rfl, rfl⟩
    · simp at hT

private theorem pivotCount_generated_nodup (cells : List ArmHigherResidueCell)
    (number : ℕ) (ordinary border : ArmHigherResidueCell → Bool → ℕ → Bool)
    (hCells : cells.Nodup) :
    (cells.flatMap fun I => [false,true].flatMap fun b =>
      (List.range number).flatMap fun j =>
        (if ordinary I b j then [⟨I,b,j,false⟩] else []) ++
        (if border I b j then [⟨I,b,j,true⟩] else []) : List ArmHigherResidualType).Nodup := by
  apply pivotCount_flatMap_nodup _ _ ArmHigherResidualType.cell hCells
  · intro I hI
    apply pivotCount_flatMap_nodup _ _ ArmHigherResidualType.parity (by simp)
    · intro b hb
      apply pivotCount_flatMap_nodup _ _ ArmHigherResidualType.period (List.nodup_range)
      · intro j hj
        split_ifs <;> simp
      · intro j hj T hT
        exact (pivotCount_two_roles_mem I b j _ _ T hT).2.2
    · intro b hb T hT
      obtain ⟨j, hj, hT⟩ := List.mem_flatMap.mp hT
      exact (pivotCount_two_roles_mem I b j _ _ T hT).2.1
  · intro I hI T hT
    obtain ⟨b, hb, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨j, hj, hT⟩ := List.mem_flatMap.mp hT
    exact (pivotCount_two_roles_mem I b j _ _ T hT).1

private theorem pivotCount_consecutive_pairwise (cuts : List ℚ)
    (hs : cuts.Pairwise (· < ·)) :
    (armHigherConsecutiveCells cuts).Pairwise (fun I J => I.lo < J.lo) := by
  induction cuts with
  | nil => simp [armHigherConsecutiveCells]
  | cons a rest ih =>
    cases rest with
    | nil => simp [armHigherConsecutiveCells]
    | cons b tail =>
      change (⟨a,b⟩ :: armHigherConsecutiveCells (b :: tail)).Pairwise _
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (List.pairwise_cons.mp hs).2⟩
      intro I hI
      exact (List.pairwise_cons.mp hs).1 I.lo
        (armHigherConsecutiveCells_endpoints hI).1

/-- The sorted formula partition never repeats a cell. -/
theorem armHigherResidueCells_nodup (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) : (armHigherResidueCells D M u x).Nodup := by
  by_cases hx : x ≤ 0
  · simp [armHigherResidueCells, hx]
  · have hs := armHigherFoldCuts_pairwise (armHigherResidueCuts D M x) [0,x]
      (by simpa using (lt_of_not_ge hx))
    have hc := pivotCount_consecutive_pairwise _ hs
    rw [armHigherResidueCells, if_neg hx]
    exact hc.imp fun {I J} hij he => by subst J; exact lt_irrefl _ hij

/-- The generated residual type list has unique records, for every shape. -/
theorem armHigherPivotTypes_nodup (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (isRow : Bool) :
    (if isRow then (armHigherPivotTypes D M u x Q).1
      else (armHigherPivotTypes D M u x Q).2).Nodup := by
  cases isRow <;>
    exact pivotCount_generated_nodup _ _ _ _ (armHigherResidueCells_nodup D M u x)

/-- Width of the intersection of a parent cell with a half-open interval. -/
def armHigherClipWidth (I : ArmHigherResidueCell) (lo hi : ℚ) : ℚ :=
  max 0 (min I.hi hi - max I.lo lo)

private theorem pivotCount_clip_cumulative (lo hi a b : ℚ) (hab : a ≤ b) (hlohi : lo ≤ hi) :
    armHigherClipWidth ⟨a,b⟩ lo hi =
      max 0 (min hi b - lo) - max 0 (min hi a - lo) := by
  unfold armHigherClipWidth
  dsimp only
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem pivotCount_clip_add (lo hi a b c : ℚ)
    (hab : a ≤ b) (hbc : b ≤ c) (hlohi : lo ≤ hi) :
    armHigherClipWidth ⟨a,b⟩ lo hi + armHigherClipWidth ⟨b,c⟩ lo hi =
      armHigherClipWidth ⟨a,c⟩ lo hi := by
  rw [pivotCount_clip_cumulative lo hi a b hab hlohi,
    pivotCount_clip_cumulative lo hi b c hbc hlohi,
    pivotCount_clip_cumulative lo hi a c (hab.trans hbc) hlohi]
  ring

private theorem pivotCount_clip_chain (lo hi : ℚ) (hlohi : lo ≤ hi)
    (a x : ℚ) (rest : List ℚ) (hs : (a :: rest).Pairwise (· < ·))
    (hb : ∀ t ∈ rest, t ≤ x) (hx : x ∈ a :: rest) :
    ((armHigherConsecutiveCells (a :: rest)).map (fun I => armHigherClipWidth I lo hi)).sum =
      armHigherClipWidth ⟨a,x⟩ lo hi := by
  induction rest generalizing a with
  | nil =>
    have hxa : x = a := by simpa using hx
    subst x
    simp only [armHigherConsecutiveCells, List.map_nil, List.sum_nil]
    unfold armHigherClipWidth
    dsimp only
    symm
    apply max_eq_left
    have hm := min_le_left a hi
    have hM := le_max_left a lo
    linarith
  | cons b rest ih =>
    have hab : a < b := (List.pairwise_cons.mp hs).1 b (List.mem_cons_self)
    have hbx : b ≤ x := hb b (List.mem_cons_self)
    have hxrest : x ∈ b :: rest := by
      rcases List.mem_cons.mp hx with hxa | hxr
      · subst x
        exact False.elim (by linarith)
      · exact hxr
    have htail := ih b (List.pairwise_cons.mp hs).2
      (fun t ht => hb t (List.mem_cons_of_mem b ht)) hxrest
    change armHigherClipWidth ⟨a,b⟩ lo hi +
      ((armHigherConsecutiveCells (b :: rest)).map (fun I => armHigherClipWidth I lo hi)).sum = _
    rw [htail]
    exact pivotCount_clip_add lo hi a b x hab.le hbx hlohi

/-- Clipped parent-cell widths telescope to the clipped full period.
The interval may be empty or disjoint from the period. -/
theorem armHigherResidueCells_clip_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x lo hi : ℚ) (hx : 0 < x) :
    ((armHigherResidueCells D M u x).map (fun I => armHigherClipWidth I lo hi)).sum =
      max 0 (min x hi - max 0 lo) := by
  by_cases hlohi : lo ≤ hi
  · let cuts := (armHigherResidueCuts D M x).foldr armHigherInsertCut [0,x]
    have hs : cuts.Pairwise (· < ·) :=
      armHigherFoldCuts_pairwise _ _ (by simpa using hx)
    have hmem (z : ℚ) : z ∈ cuts ↔ z ∈ armHigherResidueCuts D M x ∨ z = 0 ∨ z = x := by
      rw [armHigherFoldCuts_mem]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    have h0 : 0 ∈ cuts := (hmem 0).mpr (Or.inr (Or.inl rfl))
    have hlast : x ∈ cuts := (hmem x).mpr (Or.inr (Or.inr rfl))
    have hb (z : ℚ) (hz : z ∈ cuts) : 0 ≤ z ∧ z ≤ x := by
      rcases (hmem z).mp hz with hz | rfl | rfl
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
        exact ⟨(armHigherResidue_bounds hx a).1, (armHigherResidue_bounds hx a).2.le⟩
      · exact ⟨le_rfl, hx.le⟩
      · exact ⟨hx.le, le_rfl⟩
    rw [armHigherResidueCells, if_neg (not_le.mpr hx)]
    change ((armHigherConsecutiveCells cuts).map (fun I => armHigherClipWidth I lo hi)).sum = _
    cases hcuts : cuts with
    | nil => simp only [hcuts, List.not_mem_nil] at h0
    | cons a rest =>
      have hs' : (a :: rest).Pairwise (· < ·) := by simpa only [hcuts] using hs
      have h0' : 0 ∈ a :: rest := by simpa only [hcuts] using h0
      have hlast' : x ∈ a :: rest := by simpa only [hcuts] using hlast
      have ha0 : 0 ≤ a := (hb a (by simp [hcuts])).1
      have ha : a = 0 := by
        rcases List.mem_cons.mp h0' with he | ht
        · exact he.symm
        · have hh := (List.pairwise_cons.mp hs').1 0 ht
          linarith
      subst a
      have hsum := pivotCount_clip_chain lo hi hlohi 0 x rest hs'
        (fun t ht => (hb t (by simp only [hcuts, List.mem_cons]; exact Or.inr ht)).2) hlast'
      simpa only [armHigherClipWidth] using hsum
  · have hzero (I : ArmHigherResidueCell) : armHigherClipWidth I lo hi = 0 := by
      unfold armHigherClipWidth
      apply max_eq_left
      have hm := min_le_right I.hi hi
      have hM := le_max_right I.lo lo
      linarith
    simp only [hzero]
    have hsum : ((armHigherResidueCells D M u x).map (fun _ => (0 : ℚ))).sum = 0 := by simp
    rw [hsum]
    symm
    apply max_eq_left
    have hm := min_le_right x hi
    have hM := le_max_right (0 : ℚ) lo
    linarith

/-- Clamp any interval into its parent; reversed intervals give an empty cell. -/
def armHigherClipCell (I : ArmHigherResidueCell) (lo hi : ℚ) : ArmHigherResidueCell :=
  let a := max I.lo (min I.hi lo)
  ⟨a, max a (max I.lo (min I.hi hi))⟩

theorem armHigherClipCell_bounds (I : ArmHigherResidueCell) (lo hi : ℚ)
    (hI : I.lo ≤ I.hi) :
    I.lo ≤ (armHigherClipCell I lo hi).lo ∧
    (armHigherClipCell I lo hi).lo ≤ (armHigherClipCell I lo hi).hi ∧
    (armHigherClipCell I lo hi).hi ≤ I.hi := by
  unfold armHigherClipCell
  dsimp only
  have ha : max I.lo (min I.hi lo) ≤ I.hi := max_le hI (min_le_left _ _)
  exact ⟨le_max_left _ _, le_max_left _ _, max_le ha (max_le hI (min_le_left _ _))⟩

theorem armHigherClipCell_width (I : ArmHigherResidueCell) (lo hi : ℚ)
    (hI : I.lo ≤ I.hi) :
    (armHigherClipCell I lo hi).hi - (armHigherClipCell I lo hi).lo =
      armHigherClipWidth I lo hi := by
  unfold armHigherClipCell armHigherClipWidth
  dsimp only
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Both parity masses on clipped parent cells sum to the clipped full width. -/
theorem armHigherResidueCells_clip_mass_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x lo hi : ℚ) (hx : 0 < x) (period : ℕ) (border : Bool) :
    ((armHigherResidueCells D M u x).map (fun I =>
      armHigherTypeMass ⟨armHigherClipCell I lo hi, false, period, border⟩ +
      armHigherTypeMass ⟨armHigherClipCell I lo hi, true, period, border⟩)).sum =
      max 0 (min x hi - max 0 lo) := by
  rw [← armHigherResidueCells_clip_sum D M u x lo hi hx]
  congr 1
  apply List.map_congr_left
  intro I hI
  have hbounds := armHigherResidueCells_bounds D M u hx hI
  unfold armHigherTypeMass
  dsimp only
  rw [armHigherClipCell_width I lo hi hbounds.2.1.le]
  ring

private theorem pivotCount_cells_overlap {cuts : List ℚ}
    (hs : cuts.Pairwise (· < ·)) {I J : ArmHigherResidueCell}
    (hI : I ∈ armHigherConsecutiveCells cuts) (hJ : J ∈ armHigherConsecutiveCells cuts)
    (r : ℚ) (hi0 : I.lo ≤ r) (hi1 : r < I.hi) (hj0 : J.lo ≤ r) (hj1 : r < J.hi) :
    I = J := by
  have hl0 := armHigherConsecutiveCells_no_cut hs hI
    (armHigherConsecutiveCells_endpoints hJ).1
  have hl1 := armHigherConsecutiveCells_no_cut hs hJ
    (armHigherConsecutiveCells_endpoints hI).1
  have hh0 := armHigherConsecutiveCells_no_cut hs hI
    (armHigherConsecutiveCells_endpoints hJ).2
  have hh1 := armHigherConsecutiveCells_no_cut hs hJ
    (armHigherConsecutiveCells_endpoints hI).2
  have hlo : I.lo = J.lo := by rcases hl0 with h | h <;> rcases hl1 with h' | h' <;> linarith
  have hhi : I.hi = J.hi := by rcases hh0 with h | h <;> rcases hh1 with h' | h' <;> linarith
  cases I
  cases J
  simp_all

/-- A raw native label determines its cell, relative parity and period;
the role flag then determines a unique generated type record. -/
theorem armHigherPivotTypeLabels_unique (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (Q : ArmHigherPivotShape) (isRow : Bool) (T U : ArmHigherResidualType)
    (hn : 0 < n) (hp : 0 < p)
    (hT : T ∈ if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2)
    (hU : U ∈ if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2)
    (hborder : T.border = U.border) (t : ℤ)
    (ht : t ∈ armHigherTypeLabels M n p T) (hu : t ∈ armHigherTypeLabels M n p U) :
    T = U := by
  obtain ⟨ωa, ha0, hap, hal, hah, hpa, hea⟩ := (armHigher_type_labels_mem M n p T t).mp ht
  obtain ⟨ωb, hb0, hbp, hbl, hbh, hpb, heb⟩ := (armHigher_type_labels_mem M n p U t).mp hu
  have hωa : (t + armModeMoveAt M n 1) % (p : ℤ) = ωa := by
    rw [hea]
    have he : (p : ℤ) * T.period + ωa - armModeMoveAt M n 1 + armModeMoveAt M n 1 =
        ωa + (p : ℤ) * T.period := by ring
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha0 hap]
  have hωb : (t + armModeMoveAt M n 1) % (p : ℤ) = ωb := by
    rw [heb]
    have he : (p : ℤ) * U.period + ωb - armModeMoveAt M n 1 + armModeMoveAt M n 1 =
        ωb + (p : ℤ) * U.period := by ring
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb0 hbp]
  have hω : ωa = ωb := hωa.symm.trans hωb
  rw [← hω] at hbl hbh hpb heb
  have hprod : (p : ℤ) * T.period = (p : ℤ) * U.period := by omega
  have hjZ : (T.period : ℤ) = U.period :=
    mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0) hprod
  have hj : T.period = U.period := by exact_mod_cast hjZ
  have hpar : T.parity = U.parity := by
    have he : (if T.parity then (1 : ℤ) else 0) =
        (if U.parity then (1 : ℤ) else 0) := hpa.symm.trans hpb
    cases htp : T.parity
    · cases hup : U.parity
      · rfl
      · norm_num [htp, hup] at he
    · cases hup : U.parity
      · norm_num [htp, hup] at he
      · rfl
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) hnq
  have hI := (armHigher_pivot_type_occupancy D M u ((p : ℚ) / n) Q isRow T hT).1
  have hJ := (armHigher_pivot_type_occupancy D M u ((p : ℚ) / n) Q isRow U hU).1
  have hs := armHigherFoldCuts_pairwise (armHigherResidueCuts D M ((p : ℚ) / n))
    [0, (p : ℚ) / n] (by simpa using hx)
  rw [armHigherResidueCells, if_neg (not_le.mpr hx)] at hI hJ
  have hcell : T.cell = U.cell := pivotCount_cells_overlap hs hI hJ ((ωa : ℚ) / n)
    ((le_div_iff₀ hnq).mpr (by simpa [mul_comm] using hal))
    ((div_lt_iff₀ hnq).mpr (by simpa [mul_comm] using hah))
    ((le_div_iff₀ hnq).mpr (by simpa [mul_comm] using hbl))
    ((div_lt_iff₀ hnq).mpr (by simpa [mul_comm] using hbh))
  cases T
  cases U
  cases hcell
  cases hpar
  cases hj
  cases hborder
  rfl

private theorem pivotCount_find_unique {α : Type*} (xs : List α) (predicate : α → Bool)
    (a : α) (ha : a ∈ xs) (hpa : predicate a = true)
    (hunique : ∀ b, predicate b = true → b = a) : xs.find? predicate = some a := by
  cases hfind : xs.find? predicate with
  | none => exact False.elim ((List.find?_eq_none.mp hfind a ha) hpa)
  | some b => exact congrArg some (hunique b (List.find?_some hfind))

private theorem pivotCount_classify_iff {α : Type*} (bad : Prop) [Decidable bad]
    (xs : List α) (predicate : α → Bool) (a : α) (ha : a ∈ xs)
    (hunique : ∀ b, predicate b = true → predicate a = true → b = a) :
    (if bad then none else xs.find? predicate) = some a ↔ ¬bad ∧ predicate a = true := by
  by_cases hb : bad
  · simp [hb]
  · rw [if_neg hb]
    constructor
    · intro h
      exact ⟨hb, List.find?_some h⟩
    · rintro ⟨_, hpa⟩
      exact pivotCount_find_unique xs predicate a ha hpa (fun b hpb => hunique b hpb hpa)
/-- The actual native find-first classifier retains exactly the unique
matching type index outside its fixed bad-residue strips. -/
theorem armHigherPivotTypeIndex_iff (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (isRow : Bool)
    (label : ℕ × Bool)
    (a : Fin (if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2).length)
    (hn : 0 < n) (hp : 0 < p) :
    let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
    armHigherBorderedTypeIndex D M n deleted p Q isRow label = some a ↔
      ((label.1 % p : ℕ) : ℤ) ∉ armHigherPivotCountBad D M n p deleted ∧
      (ts.get a).border = label.2 ∧
      (label.1 : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p (ts.get a) := by
  classical
  let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
    else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
  let predicate (b : Fin ts.length) : Bool := decide
    ((ts.get b).border = label.2 ∧
      (label.1 : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p (ts.get b))
  change (if ((label.1 % p : ℕ) : ℤ) ∈ armHigherPivotCountBad D M n p deleted then none
    else (List.finRange ts.length).find? predicate) = some a ↔ _
  have hnodup : ts.Nodup :=
    armHigherPivotTypes_nodup D M (p % armConductor D) ((p : ℚ) / n) Q isRow
  have huniq (b : Fin ts.length) (hpb : predicate b = true) (hpa : predicate a = true) : b = a := by
    have hpb' : (ts.get b).border = label.2 ∧
        (label.1 : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p (ts.get b) :=
      of_decide_eq_true hpb
    have hpa' : (ts.get a).border = label.2 ∧
        (label.1 : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p (ts.get a) :=
      of_decide_eq_true hpa
    have he : ts.get b = ts.get a := armHigherPivotTypeLabels_unique D M n p
      (p % armConductor D) Q isRow (ts.get b) (ts.get a) hn hp
      (List.get_mem ts b) (List.get_mem ts a) (hpb'.1.trans hpa'.1.symm)
      ((label.1 : ℤ) - armModeMoveAt M n 1) hpb'.2 hpa'.2
    exact hnodup.get_inj_iff.mp he
  exact (pivotCount_classify_iff
    (((label.1 % p : ℕ) : ℤ) ∈ armHigherPivotCountBad D M n p deleted)
    (List.finRange ts.length) predicate a (by simp) huniq).trans
      (by simp only [predicate, decide_eq_true_eq, ts])
/-- Native shifted list membership is exactly physical-side membership. -/
theorem armHigherNativePhysicalLabels_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (isRow : Bool) (w : ℕ) :
    w ∈ armHigherNativePhysicalLabels D M n deleted isRow ↔
      (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherPhysicalSide M n deleted isRow := by
  classical
  let F := armNativeFrame D M n deleted (0 : ℚ)
  let node : Fin F.n → ℤ := fun i => if isRow then F.xs i else F.ys i
  have hside : armHigherPhysicalSide M n deleted isRow = Finset.univ.image node := by
    rw [armHigherPhysicalSide_frame D M n deleted (0 : ℚ) isRow]
    cases isRow <;> rfl
  have hnode0 (i : Fin F.n) : 0 ≤ node i := by
    have hm : node i ∈ armHigherPhysicalSide M n deleted isRow := by
      rw [hside]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rcases (armHigher_physical_side_mem M n deleted isRow (node i)).mp hm with hc | hs
    · exact hc.1
    · exact (Int.natCast_nonneg n).trans hs.1
  have hlabels : armHigherNativePhysicalLabels D M n deleted isRow =
      (List.finRange F.n).map (fun i => (node i).toNat + armModeMoveAt M n 1) := rfl
  rw [hlabels]
  constructor
  · intro hw
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hw
    rw [← hi]
    have hcast : (((node i).toNat + armModeMoveAt M n 1 : ℕ) : ℤ) -
        armModeMoveAt M n 1 = node i := by
      rw [Nat.cast_add, Int.toNat_of_nonneg (hnode0 i)]
      omega
    rw [hcast, hside]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · intro hw
    rw [hside] at hw
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
    apply List.mem_map.mpr
    refine ⟨i, by simp, ?_⟩
    have hcast : (((node i).toNat + armModeMoveAt M n 1 : ℕ) : ℤ) = (w : ℤ) := by
      rw [Nat.cast_add, Int.toNat_of_nonneg (hnode0 i)]
      linarith only [hi]
    exact_mod_cast hcast

/-- The native period dictionary for an arbitrary shape and orientation.
The existing folded dictionary's scaling and parity helpers are reused. -/
theorem armHigherPivotNative_period_mem (Q : ArmHigherPivotShape) (p : ℕ) (rowParity : Bool)
    (ω period : ℕ) (isRow : Bool) (hp : 0 < p) (hpodd : p % 2 = 1) (hω : ω < p) :
    period * p + ω ∈
      (⟨0,Q.principalPeriods,Q.alternatingPeriods,rowParity,Q.probeDegree⟩ : TranslatedLownerPivot).labels p isRow ↔
    period ∈ (if isRow then (armHigherPivotPeriods Q ((ω % 2 == 0) != rowParity)).1
      else (armHigherPivotPeriods Q ((ω % 2 == 0) != rowParity)).2) := by
  have hpar := foldNativeParity period p ω rowParity isRow hpodd
  have hm := foldScale_lt Q.principalPeriods p period ω hp hω
  have hlo := foldScale_le Q.principalPeriods p period ω hp hω
  have hhi := foldScale_lt (Q.principalPeriods + Q.alternatingPeriods) p period ω hp hω
  have hsum : Q.principalPeriods * p + Q.alternatingPeriods * p =
      (Q.principalPeriods + Q.alternatingPeriods) * p := by ring
  cases isRow <;>
    simp only [TranslatedLownerPivot.labels, armHigherPivotPeriods,
      Bool.false_eq_true, ite_false, ite_true, Nat.zero_mul, zero_add,
      List.map_id', List.mem_append, List.mem_filter, List.mem_range, foldRangeOffset_mem,
      Nat.zero_le, true_and, Prod.fst, Prod.snd] at *
  all_goals rw [hsum, hm, hlo, hhi]
  all_goals rw [hpar]

private theorem pivotCount_native_coordinates (M : TranslatedArmMode) (n p : ℕ)
    (T : ArmHigherResidualType) (w : ℕ) (hp : 0 < p)
    (ht : (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p T) :
    ∃ ω : ℕ, ω < p ∧ w = T.period * p + ω ∧
      (ω + n + armModeMoveAt M n 1) % 2 = (if T.parity then 1 else 0) := by
  obtain ⟨ω, hω0, hωp, _, _, hpar, he⟩ :=
    (armHigher_type_labels_mem M n p T ((w : ℤ) - armModeMoveAt M n 1)).mp ht
  have hcast : (ω.toNat : ℤ) = ω := Int.toNat_of_nonneg hω0
  have hpNat : ω.toNat < p := by exact_mod_cast (show (ω.toNat : ℤ) < p by rwa [hcast])
  have heZ : (w : ℤ) = (T.period : ℤ) * p + ω.toNat := by
    rw [hcast]
    nlinarith only [he]
  have heNat : w = T.period * p + ω.toNat := by exact_mod_cast heZ
  have hparZ : (((ω.toNat : ℤ) + n + armModeMoveAt M n 1) % 2) =
      (if T.parity then 1 else 0) := by rwa [hcast]
  have hparNat : (ω.toNat + n + armModeMoveAt M n 1) % 2 =
      (if T.parity then 1 else 0) := by exact_mod_cast hparZ
  exact ⟨ω.toNat, hpNat, heNat, hparNat⟩

private theorem pivotCount_relative_parity (ω n G : ℕ) (b : Bool)
    (hb : (ω + n + G) % 2 = if b then 1 else 0) :
    ((ω % 2 == 0) != ((n + G) % 2 == 0)) = b := by
  have hb' : (ω % 2 + (n + G) % 2) % 2 = if b then 1 else 0 := by
    rw [← Nat.add_mod]
    simpa only [Nat.add_assoc] using hb
  have hw : ω % 2 = 0 ∨ ω % 2 = 1 := by omega
  have hg : (n + G) % 2 = 0 ∨ (n + G) % 2 = 1 := by omega
  rcases hw with hw | hw <;> rcases hg with hg | hg <;> cases b
  all_goals norm_num [hw, hg] at hb'
  all_goals norm_num [hw, hg]
/-- At a raw type label, actual pivot membership is exactly period membership
in the corresponding relative-parity formula list. -/
theorem armHigherBorderedPivotLabels_type_mem (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) (T : ArmHigherResidualType) (w : ℕ)
    (hp : 0 < p) (hpodd : p % 2 = 1)
    (ht : (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p T) :
    w ∈ armHigherBorderedPivotLabels M n p Q isRow ↔
      T.period ∈ (if isRow then (armHigherPivotPeriods Q T.parity).1
        else (armHigherPivotPeriods Q T.parity).2) := by
  obtain ⟨ω, hω, he, hpar⟩ := pivotCount_native_coordinates M n p T w hp ht
  have hb := pivotCount_relative_parity ω n (armModeMoveAt M n 1) T.parity hpar
  rw [he]
  change T.period * p + ω ∈
    (⟨0,Q.principalPeriods,Q.alternatingPeriods,(n + armModeMoveAt M n 1) % 2 == 0,
      Q.probeDegree⟩ : TranslatedLownerPivot).labels p isRow ↔ _
  simpa only [hb] using armHigherPivotNative_period_mem Q p
    ((n + armModeMoveAt M n 1) % 2 == 0) ω T.period isRow hp hpodd hω

private theorem pivotCount_two_roles_constraints (I : ArmHigherResidueCell) (b : Bool)
    (j : ℕ) (ordinary border : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ (if ordinary then [⟨I,b,j,false⟩] else []) ++
      (if border then [⟨I,b,j,true⟩] else [])) :
    (T.border = false → ordinary = true) ∧ (T.border = true → border = true) := by
  rcases List.mem_append.mp hT with hT | hT
  · split at hT
    · have he := List.mem_singleton.mp hT
      subst T
      simp_all only [Bool.false_eq_true, false_implies, implies_true, and_self]
    · simp at hT
  · split at hT
    · have he := List.mem_singleton.mp hT
      subst T
      simp_all only [Bool.true_eq_false, false_implies, implies_true, and_self]
    · simp at hT

/-- Generated ordinary types omit their own pivot; generated border types
belong to the opposite pivot. This is exactly A2's role selection. -/
theorem armHigherPivotType_period_role (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (isRow : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ if isRow then (armHigherPivotTypes D M u x Q).1
      else (armHigherPivotTypes D M u x Q).2) :
    if T.border then
      T.period ∈ (if isRow then (armHigherPivotPeriods Q T.parity).2
        else (armHigherPivotPeriods Q T.parity).1)
    else T.period ∉ (if isRow then (armHigherPivotPeriods Q T.parity).1
        else (armHigherPivotPeriods Q T.parity).2) := by
  cases isRow <;>
    simp only [armHigherPivotTypes, Bool.false_eq_true, ite_false, ite_true] at hT ⊢
  all_goals
    obtain ⟨I, _, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨b, _, hT⟩ := List.mem_flatMap.mp hT
    obtain ⟨j, _, hT⟩ := List.mem_flatMap.mp hT
    have hfields := pivotCount_two_roles_mem I b j _ _ T hT
    have hconditions := pivotCount_two_roles_constraints I b j _ _ T hT
    rw [hfields.2.1, hfields.2.2]
    cases hrole : T.border
    · rw [if_neg Bool.false_ne_true]
      have hc := (Bool.and_eq_true_iff.mp (hconditions.1 hrole)).2
      intro hmem
      have hh := List.contains_iff_mem.mpr hmem
      rw [hh] at hc
      cases hc
    · rw [if_pos rfl]
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (hconditions.2 hrole)).1

/-- Every actual residual role is enumerated once. -/
theorem armHigherBorderedLabels_nodup (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (isRow : Bool) :
    (armHigherBorderedLabels D M n deleted p Q isRow).Nodup := by
  unfold armHigherBorderedLabels
  exact residual_nodup _ _ _ _ (armHigherNativePhysicalLabels_nodup D M n deleted isRow)
    (armHigherBorderedPivotLabels_nodup M n p Q (!isRow))

/-- At a generated raw type, residual-list membership is exactly its already
counted physical ordinary or opposite missing-pivot membership. -/
theorem armHigherBorderedLabels_type_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p u : ℕ) (Q : ArmHigherPivotShape) (isRow : Bool)
    (T : ArmHigherResidualType) (w : ℕ) (hp : 0 < p) (hpodd : p % 2 = 1)
    (hT : T ∈ if isRow then (armHigherPivotTypes D M u ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M u ((p : ℚ) / n) Q).2)
    (ht : (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p T) :
    (w,T.border) ∈ armHigherBorderedLabels D M n deleted p Q isRow ↔
      if T.border then
        (w : ℤ) - armModeMoveAt M n 1 ∉ armHigherPhysicalSide M n deleted (!isRow)
      else (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherPhysicalSide M n deleted isRow := by
  have hrole := armHigherPivotType_period_role D M u ((p : ℚ) / n) Q isRow T hT
  cases hborder : T.border
  · have hown : w ∉ armHigherBorderedPivotLabels M n p Q isRow := by
      rw [armHigherBorderedPivotLabels_type_mem M n p Q isRow T w hp hpodd ht]
      simpa only [hborder, Bool.false_eq_true, ite_false] using hrole
    simp [armHigherBorderedLabels, translatedLownerResidual, hborder, hown,
      armHigherNativePhysicalLabels_mem]
  · have hopp : w ∈ armHigherBorderedPivotLabels M n p Q (!isRow) := by
      apply (armHigherBorderedPivotLabels_type_mem M n p Q (!isRow) T w hp hpodd ht).mpr
      cases isRow <;>
        simpa only [hborder, ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] using hrole
    simp [armHigherBorderedLabels, translatedLownerResidual, hborder, hopp,
      armHigherNativePhysicalLabels_mem]

/-- Explicit any-shape count debit, specialized by Q and F to their period bound. -/
def armHigherPivotCountDebit (D : TranslatedArmDesign) (M : TranslatedArmMode) (B : ℕ) : ℕ :=
  100 * (armHigherOrder D + 1) * B * (armHigherResidualCountError D M + D.depth + 55)

/-- Assignment potential on an actual retained index, with full strip debit. -/
def armHigherPivotCountPotential {d m : ℕ} (h : ℕ) (vs : List ℕ)
    (types : Fin d → Option (Fin m)) (i : Fin d) : ℕ :=
  ((types i).map (fun j => vs.getD j.val 0)).getD h

private theorem pivotCount_trim_mem (raw side opposite bad : Finset ℤ) (border : Bool)
    (residue : ℤ → ℤ) (t : ℤ) :
    t ∈ ((if border then raw \ opposite else raw ∩ side) \
      (raw.filter fun z => residue z ∈ bad)) ↔
      t ∈ raw ∧ (if border then t ∉ opposite else t ∈ side) ∧ residue t ∉ bad := by
  classical
  cases border <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Finset.mem_sdiff,
      Finset.mem_inter, Finset.mem_filter] <;> tauto
private theorem pivotCount_good_labels_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (isRow : Bool) (T : ArmHigherResidualType) (t : ℤ) :
    t ∈ armHigherPivotTypeGoodLabels D M n deleted p isRow T ↔
      t ∈ armHigherTypeLabels M n p T ∧
      (if T.border then t ∉ armHigherPhysicalSide M n deleted (!isRow)
       else t ∈ armHigherPhysicalSide M n deleted isRow) ∧
      (t + armModeMoveAt M n 1) % (p : ℤ) ∉ armHigherPivotCountBad D M n p deleted := by
  exact pivotCount_trim_mem (armHigherTypeLabels M n p T)
    (armHigherPhysicalSide M n deleted isRow) (armHigherPhysicalSide M n deleted (!isRow))
    (armHigherPivotCountBad D M n p deleted) T.border
    (fun z => (z + armModeMoveAt M n 1) % (p : ℤ)) t
private theorem pivotCount_type_shift_nonneg (M : TranslatedArmMode) (n p : ℕ)
    (T : ArmHigherResidualType) (t : ℤ) (ht : t ∈ armHigherTypeLabels M n p T) :
    0 ≤ t + armModeMoveAt M n 1 := by
  obtain ⟨ω, hω0, _, _, _, _, he⟩ := (armHigher_type_labels_mem M n p T t).mp ht
  have hm := mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg T.period)
  rw [he]
  omega

private theorem pivotCount_index_card {α : Type*} [DecidableEq α]
    (xs : List α) (d : ℕ) (hd : xs.length = d) (fallback : α)
    (P : α → Prop) [DecidablePred P] (hnodup : xs.Nodup) :
    ((Finset.univ : Finset (Fin d)).filter (fun i => P (xs.getD i.val fallback))).card =
      (xs.toFinset.filter P).card := by
  apply Finset.card_bij (fun i _ => xs.getD i.val fallback)
  · intro i hi
    have hi' : i.val < xs.length := by omega
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr ?_, (Finset.mem_filter.mp hi).2⟩
    rw [List.getD_eq_getElem xs fallback hi']
    exact List.getElem_mem hi'
  · intro i hi j hj he
    apply Fin.ext
    exact (hnodup.getD_inj (by omega) (by omega)).mp he
  · intro a ha
    obtain ⟨hamem, hP⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hamem)
    let j : Fin d := ⟨i.val, by omega⟩
    have hget : xs.getD j.val fallback = a := by
      change xs.getD i.val fallback = a
      rw [List.getD_eq_get xs fallback i]
      exact hi
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hget]⟩, hget⟩

private theorem pivotCount_classified_labels_mem
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool)
    (a : Fin (if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2).length)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p % 2 = 1) (label : ℕ × Bool) :
    let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
    label ∈ ((armHigherBorderedLabels D M n deleted p Q isRow).toFinset.filter
      (fun l => armHigherBorderedTypeIndex D M n deleted p Q isRow l = some a)) ↔
      (label.1 : ℤ) - armModeMoveAt M n 1 ∈
        armHigherPivotTypeGoodLabels D M n deleted p isRow (ts.get a) ∧
        label.2 = (ts.get a).border := by
  classical
  let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
    else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
  have hmod : (((label.1 : ℤ) - armModeMoveAt M n 1 + armModeMoveAt M n 1) % (p : ℤ)) =
      ((label.1 % p : ℕ) : ℤ) := by simp only [sub_add_cancel, Int.natCast_emod]
  constructor
  · intro hl
    obtain ⟨hlmem, hltype⟩ := Finset.mem_filter.mp hl
    have hm := (armHigherPivotTypeIndex_iff D M n deleted p Q isRow label a hn hp).mp hltype
    have htag : (label.1,(ts.get a).border) ∈ armHigherBorderedLabels D M n deleted p Q isRow := by
      have hflag : (ts.get a).border = label.2 := hm.2.1
      have he : (label.1,(ts.get a).border) = label := Prod.ext rfl hflag
      rw [he]
      exact List.mem_toFinset.mp hlmem
    have hres := (armHigherBorderedLabels_type_mem D M n deleted p (p % armConductor D)
      Q isRow (ts.get a) label.1 hp hpodd (List.get_mem ts a) hm.2.2).mp htag
    refine ⟨(pivotCount_good_labels_mem D M n deleted p isRow (ts.get a) _).mpr
      ⟨hm.2.2, hres, ?_⟩, hm.2.1.symm⟩
    rw [hmod]
    exact hm.1
  · rintro ⟨hgood, hflag⟩
    obtain ⟨hraw, hres, hbad⟩ :=
      (pivotCount_good_labels_mem D M n deleted p isRow (ts.get a) _).mp hgood
    have htag := (armHigherBorderedLabels_type_mem D M n deleted p (p % armConductor D)
      Q isRow (ts.get a) label.1 hp hpodd (List.get_mem ts a) hraw).mpr hres
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr ?_,
      (armHigherPivotTypeIndex_iff D M n deleted p Q isRow label a hn hp).mpr ⟨?_, hflag.symm, hraw⟩⟩
    · have he : (label.1,(ts.get a).border) = label := Prod.ext rfl hflag.symm
      rwa [he] at htag
    · rw [hmod] at hbad
      exact hbad

/-- Actual retained classifier fibres have exactly the trimmed TypeMass count. -/
theorem armHigherPivotType_fibre_count (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (isRow : Bool)
    (d : ℕ) (hd : (armHigherBorderedLabels D M n deleted p Q isRow).length = d)
    (a : Fin (if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2).length)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p % 2 = 1) :
    let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
      else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
    ((Finset.univ : Finset (Fin d)).filter (fun i =>
      armHigherBorderedTypeIndex D M n deleted p Q isRow
        ((armHigherBorderedLabels D M n deleted p Q isRow).getD i.val (0,false)) = some a)).card =
      armHigherPivotTypeGoodCount D M n deleted p isRow (ts.get a) := by
  classical
  let xs := armHigherBorderedLabels D M n deleted p Q isRow
  let ts := if isRow then (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).1
    else (armHigherPivotTypes D M (p % armConductor D) ((p : ℚ) / n) Q).2
  let retained := xs.toFinset.filter fun l => armHigherBorderedTypeIndex D M n deleted p Q isRow l = some a
  have hcard : retained.card = (armHigherPivotTypeGoodLabels D M n deleted p isRow (ts.get a)).card := by
    apply Finset.card_bij (fun l _ => (l.1 : ℤ) - armModeMoveAt M n 1)
    · intro l hl
      exact ((pivotCount_classified_labels_mem D M n deleted p Q isRow a hn hp hpodd l).mp hl).1
    · intro l hl k hk he
      have hl' := (pivotCount_classified_labels_mem D M n deleted p Q isRow a hn hp hpodd l).mp hl
      have hk' := (pivotCount_classified_labels_mem D M n deleted p Q isRow a hn hp hpodd k).mp hk
      apply Prod.ext
      · exact_mod_cast (show (l.1 : ℤ) = k.1 by omega)
      · exact hl'.2.trans hk'.2.symm
    · intro t ht
      have hraw := ((pivotCount_good_labels_mem D M n deleted p isRow (ts.get a) t).mp ht).1
      have hnonneg := pivotCount_type_shift_nonneg M n p (ts.get a) t hraw
      let l : ℕ × Bool := ((t + armModeMoveAt M n 1).toNat, (ts.get a).border)
      have hcast : (l.1 : ℤ) - armModeMoveAt M n 1 = t := by
        change (((t + armModeMoveAt M n 1).toNat : ℕ) : ℤ) - armModeMoveAt M n 1 = t
        rw [Int.toNat_of_nonneg hnonneg]
        omega
      refine ⟨l, (pivotCount_classified_labels_mem D M n deleted p Q isRow a hn hp hpodd l).mpr
        ⟨?_, rfl⟩, hcast⟩
      rwa [hcast]
  calc
    _ = retained.card := pivotCount_index_card xs d hd (0,false)
      (fun l => armHigherBorderedTypeIndex D M n deleted p Q isRow l = some a)
      (armHigherBorderedLabels_nodup D M n deleted p Q isRow)
    _ = armHigherPivotTypeGoodCount D M n deleted p isRow (ts.get a) := hcard

private theorem pivotCount_chain_cover (a x r : ℚ) (rest : List ℚ)
    (har : a ≤ r) (hrx : r < x) (hx : x ∈ a :: rest) :
    ∃ I ∈ armHigherConsecutiveCells (a :: rest), I.lo ≤ r ∧ r < I.hi := by
  induction rest generalizing a with
  | nil =>
    have he : x = a := by simpa using hx
    subst x
    exact False.elim (by linarith)
  | cons b rest ih =>
    by_cases hrb : r < b
    · exact ⟨⟨a,b⟩, List.mem_cons_self, har, hrb⟩
    · have hx' : x ∈ b :: rest := by
        rcases List.mem_cons.mp hx with he | hm
        · subst x
          exact False.elim (by linarith)
        · exact hm
      obtain ⟨I, hI, hIr⟩ := ih b (le_of_not_gt hrb) hx'
      exact ⟨I, List.mem_cons_of_mem _ hI, hIr⟩

/-- Every residue in the full half-open period belongs to a formula cell. -/
theorem armHigherResidueCells_cover (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) (r : ℚ) (hr0 : 0 ≤ r) (hrx : r < x) :
    ∃ I ∈ armHigherResidueCells D M u x, I.lo ≤ r ∧ r < I.hi := by
  let cuts := (armHigherResidueCuts D M x).foldr armHigherInsertCut [0,x]
  have hs : cuts.Pairwise (· < ·) := armHigherFoldCuts_pairwise _ _ (by simpa using hx)
  have h0 : 0 ∈ cuts := (armHigherFoldCuts_mem _ _ 0).mpr (Or.inr (by simp))
  have hlast : x ∈ cuts := (armHigherFoldCuts_mem _ _ x).mpr (Or.inr (by simp))
  rw [armHigherResidueCells, if_neg (not_le.mpr hx)]
  change ∃ I ∈ armHigherConsecutiveCells cuts, I.lo ≤ r ∧ r < I.hi
  cases hcuts : cuts with
  | nil => simp only [hcuts, List.not_mem_nil] at h0
  | cons a rest =>
    have hs' : (a :: rest).Pairwise (· < ·) := by simpa only [hcuts] using hs
    have h0' : 0 ∈ a :: rest := by simpa only [hcuts] using h0
    have hx' : x ∈ a :: rest := by simpa only [hcuts] using hlast
    have ha0 : a ≤ 0 := by
      rcases List.mem_cons.mp h0' with he | hm
      · exact he.symm.le
      · exact ((List.pairwise_cons.mp hs').1 0 hm).le
    exact pivotCount_chain_cover a x r rest (ha0.trans hr0) hrx hx'

private theorem pivotCount_cell_cut_mem (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) (I : ArmHigherResidueCell)
    (hI : I ∈ armHigherResidueCells D M u x) :
    I.lo ∈ 0 :: x :: armHigherResidueCuts D M x := by
  rw [armHigherResidueCells, if_neg (not_le.mpr hx)] at hI
  have he := (armHigherConsecutiveCells_endpoints hI).1
  rcases (armHigherFoldCuts_mem _ _ I.lo).mp he with hm | hm
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  · exact List.mem_append_left _ hm

private theorem pivotCount_endpoint_list_mem (n m G p j : ℕ) (lo : ℚ) (t : ℤ)
    (ht : t ∈ [0,(n : ℤ),(n : ℤ)+2*m,(n : ℤ)+2*m+1,(n : ℤ)+2*m+2,
      (p : ℤ)*j+⌊(n : ℚ)*lo⌋-G]) :
    t ∈ [0,(n : ℤ),(n : ℤ)+2*m,(n : ℤ)+2*m+1,(n : ℤ)+2*m+2] ∨
      t = (p : ℤ)*j+⌊(n : ℚ)*lo⌋-G := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  tauto
set_option maxHeartbeats 600000 in
private theorem pivotCount_good_not_endpoint (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : M.Covers D.shifts) (n p u : ℕ) (deleted : List ℕ)
    (T : ArmHigherResidualType) (w : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hI : T.cell ∈ armHigherResidueCells D M u ((p : ℚ) / n))
    (ht : (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p T)
    (hgood : ((w % p : ℕ) : ℤ) ∉ armHigherPivotCountBad D M n p deleted) :
    (w : ℤ) - armModeMoveAt M n 1 ∉ armHigherEndpointBad M n p deleted T := by
  let G := armModeMoveAt M n 1
  let m := armModeSuffixAt M n
  let g := armModeRankMove M 1
  let s := armModeRankSuffix M
  let σ := w % p
  have hσ : σ < p := Nat.mod_lt w hp
  obtain ⟨ω, hω, hw, _⟩ := pivotCount_native_coordinates M n p T w hp ht
  have hωσ : ω = σ := by
    have hh : w % p = ω := by
      rw [hw]
      simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hω]
    exact hh.symm
  have hwσ : w = T.period * p + σ := by rwa [hωσ] at hw
  have hcut (c : ℚ) (hc : c ∈ [g,g+1,g+1+2*s]) :
      armHigherResidue ((p : ℚ) / n) c ∈
        0 :: ((p : ℚ) / n) :: armHigherResidueCuts D M ((p : ℚ) / n) := by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    unfold armHigherResidueCuts
    exact List.mem_map.mpr ⟨c, List.mem_append_left _ hc, rfl⟩
  have haway (c : ℚ) (hc : c ∈ [g,g+1,g+1+2*s]) :
      (4 : ℚ) < |(w : ℚ) - n*c| := by
    have hh := armHigherGoodResidue_period_margin D M n p σ deleted hn hp hσ hgood
      c (hcut c hc) (T.period : ℤ)
    have heQ : (w : ℚ) = (T.period : ℚ) * p + σ := by exact_mod_cast hwσ
    rw [heQ]
    simpa only [Int.cast_natCast] using hh
  have hround := armHigherPivotRoundedCuts D M n hM
  change |(G : ℚ) - n*g| ≤ 1 ∧
    |((G+n : ℕ) : ℚ) - n*(g+1)| ≤ 1 ∧
    |((G+n+2*m : ℕ) : ℚ) - n*(g+1+2*s)| ≤ 3 at hround
  have hG := Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hM 1) (Nat.cast_nonneg n))
  have hm := Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (Nat.cast_nonneg n))
  change (G : ℚ) ≤ g*n at hG
  change (m : ℚ) ≤ s*n at hm
  have hupper : ((G+n+2*m : ℕ) : ℚ) ≤ n*(g+1+2*s) := by
    push_cast
    nlinarith only [hG, hm]
  have hfar (j : ℕ) (hj : j ≤ 2) :
      |((G+n+2*m : ℕ) : ℚ) + j - n*(g+1+2*s)| ≤ 3 := by
    obtain ⟨hl, _⟩ := abs_le.mp hround.2.2
    have hjR : (j : ℚ) ≤ 2 := by exact_mod_cast hj
    have hj0 := Nat.cast_nonneg (α := ℚ) j
    apply abs_le.mpr
    constructor <;> linarith only [hl, hupper, hjR, hj0]
  have hsmall (t : ℤ)
      (hz : t ∈ [0,(n : ℤ),(n : ℤ)+2*m,(n : ℤ)+2*m+1,(n : ℤ)+2*m+2]) :
      ∃ c ∈ [g,g+1,g+1+2*s], |(t : ℚ) + G - n*c| ≤ 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨g, by simp, by simpa only [Int.cast_zero, zero_add] using hround.1.trans (by norm_num)⟩
    · refine ⟨g+1, by simp, ?_⟩
      convert hround.2.1.trans (by norm_num : (1 : ℚ) ≤ 3) using 2 <;> push_cast <;> ring
    · refine ⟨g+1+2*s, by simp, ?_⟩
      convert hfar 0 (by omega) using 2 <;> push_cast <;> ring
    · refine ⟨g+1+2*s, by simp, ?_⟩
      convert hfar 1 (by omega) using 2 <;> push_cast <;> ring
    · refine ⟨g+1+2*s, by simp, ?_⟩
      convert hfar 2 (by omega) using 2 <;> push_cast <;> ring
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos (by exact_mod_cast hp) hnQ
  have hIb := armHigherResidueCells_bounds D M u hx hI
  have hleft := pivotCount_cell_cut_mem D M u hx T.cell hI
  have hresidue := armHigherResidue_eq_self hx hIb.1 (hIb.2.1.trans_le hIb.2.2)
  have hleftCut : armHigherResidue ((p : ℚ) / n) T.cell.lo ∈
      0 :: ((p : ℚ) / n) :: armHigherResidueCuts D M ((p : ℚ) / n) := by rwa [hresidue]
  have hleftAway := armHigherGoodResidue_period_margin D M n p σ deleted hn hp hσ hgood
    T.cell.lo hleftCut 0
  simp only [Int.cast_zero, zero_mul, zero_add] at hleftAway
  intro hbad
  change (w : ℤ) - G ∈ _ at hbad
  simp only [armHigherEndpointBad, List.mem_toFinset, List.mem_append] at hbad
  rcases hbad with hz | hd
  · have hz' : (w : ℤ) - G ∈
        [0,(n : ℤ),(n : ℤ)+2*m,(n : ℤ)+2*m+1,(n : ℤ)+2*m+2] ∨
        (w : ℤ) - G = (p : ℤ)*T.period + ⌊(n : ℚ)*T.cell.lo⌋ - G := by
      exact pivotCount_endpoint_list_mem n m G p T.period T.cell.lo _ hz
    rcases hz' with hz | hz
    · obtain ⟨c, hc, hdist⟩ := hsmall _ hz
      have hdist' : |(w : ℚ) - n*c| ≤ 3 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_add_cancel] using hdist
      linarith only [hdist', haway c hc]
    · have hwZ : (w : ℤ) = (p : ℤ)*T.period + σ := by
        exact_mod_cast (show w = p*T.period + σ by nlinarith only [hwσ])
      have hfloor : (σ : ℤ) = ⌊(n : ℚ)*T.cell.lo⌋ := by omega
      have hfl := Int.floor_le ((n : ℚ)*T.cell.lo)
      have hfu := Int.lt_floor_add_one ((n : ℚ)*T.cell.lo)
      rw [← hfloor] at hfl hfu
      simp only [Int.cast_natCast] at hfl hfu
      have hdist : |(σ : ℚ) - n*T.cell.lo| ≤ 1 := by
        apply abs_le.mpr
        constructor <;> linarith only [hfl, hfu]
      linarith only [hdist, hleftAway]
  · obtain ⟨d, hd, he⟩ := List.mem_map.mp hd
    have hwDel : w = d + G := by exact_mod_cast (show (w : ℤ) = d + G by omega)
    have hnot := armResidueBad_not_deleted
      (cuts := (0 :: ((p : ℚ)/n) :: armHigherResidueCuts D M ((p : ℚ)/n)).toFinset)
      (r := n) (p := p) (B := 4) (σ := σ) (j := T.period)
      (deleted := deleted.map (· + G)) hσ hgood
    have hw' : σ + p*T.period = d+G := by nlinarith only [hwσ, hwDel]
    apply hnot
    rw [hw']
    exact List.mem_map.mpr ⟨d,hd,rfl⟩
/-- Outside the fixed residue strips, physical occupancy equals the A2
midpoint occupancy; the original TypeMass regularity proof is reused. -/
theorem armHigherPivot_good_physical (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (n p u : ℕ) (deleted : List ℕ) (isRow : Bool)
    (T : ArmHigherResidualType) (w : ℕ) (hn : 0 < n) (hp : 0 < p) (hpodd : p % 2 = 1)
    (hI : T.cell ∈ armHigherResidueCells D M u ((p : ℚ) / n))
    (ht : (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p T)
    (hgood : ((w % p : ℕ) : ℤ) ∉ armHigherPivotCountBad D M n p deleted) :
    (w : ℤ) - armModeMoveAt M n 1 ∈ armHigherPhysicalSide M n deleted isRow ↔
      let g := armModeRankMove M 1
      let s := armModeRankSuffix M
      let v := (T.period : ℚ)*((p : ℚ)/n) + armHigherCellMid T.cell
      (g ≤ v ∧ v < g+1) ∨
        (g+1 ≤ v ∧ v < g+1+2*s ∧ armHigherRowParity T.period T.parity = isRow) := by
  exact armHigher_type_physical_regular D M hM n p u hn hp hpodd deleted isRow T T.cell
    hI le_rfl le_rfl _ ht (pivotCount_good_not_endpoint D M hM n p u deleted T w hn hp hI ht hgood)

private theorem pivotCount_option_sum {R : Type*} [Semiring R] {d m : ℕ}
    (types : Fin d → Option (Fin m)) (weight : Option (Fin m) → R) :
    (∑ i, weight (types i)) =
      (((Finset.univ : Finset (Fin d)).filter (fun i => types i = none)).card : R) * weight none +
      ∑ j : Fin m,
        (((Finset.univ : Finset (Fin d)).filter (fun i => types i = some j)).card : R) * weight (some j) := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ types weight, Fintype.sum_option]
  simp only [Finset.sum_const, nsmul_eq_mul]

private theorem pivotCount_indexed_error {m : ℕ} (count mass weight : Fin m → ℝ)
    (C W : ℝ) (hC : 0 ≤ C)
    (hc : ∀ i, |count i - mass i| ≤ C) (hw : ∀ i, |weight i| ≤ W) :
    |(∑ i, count i * weight i) - (∑ i, mass i * weight i)| ≤ (m : ℝ) * C * W := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, |count i * weight i - mass i * weight i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, C * W := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hc i) (hw i) (abs_nonneg _) hC
    _ = (m : ℝ) * C * W := by simp; ring


private theorem pivotCount_emit_type (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (isRow : Bool)
    (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) (border : Bool)
    (hI : I ∈ armHigherResidueCells D M u x)
    (hj : j < max (⌊(armModeRankMove M 1 + 1 + 2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods))
    (hrole :
      let g := armModeRankMove M 1
      let s := armModeRankSuffix M
      let periods := armHigherPivotPeriods Q b
      let own := if isRow then periods.1 else periods.2
      let opposite := if isRow then periods.2 else periods.1
      let w := (j : ℚ)*x + armHigherCellMid I
      let common := decide (g ≤ w ∧ w < g+1)
      let suffix := decide (g+1 ≤ w ∧ w < g+1+2*s)
      let parity := armHigherRowParity j b
      let here := common || (suffix && parity == isRow)
      let there := common || (suffix && parity != isRow)
      if border then (opposite.contains j && !there) = true
      else (here && !(own.contains j)) = true) :
    (⟨I,b,j,border⟩ : ArmHigherResidualType) ∈
      (if isRow then (armHigherPivotTypes D M u x Q).1
       else (armHigherPivotTypes D M u x Q).2) := by
  cases isRow <;>
    simp only [armHigherPivotTypes, Bool.false_eq_true, ite_false, ite_true]
  all_goals
    apply List.mem_flatMap.mpr
    refine ⟨I,hI,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b,by cases b <;> simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr hj,?_⟩
    cases border
    · apply List.mem_append_left
      split
      · simp
      · rename_i hc
        exact False.elim (hc hrole)
    · apply List.mem_append_right
      split
      · simp
      · rename_i hc
        exact False.elim (hc hrole)


private theorem pivotCount_bad_grid_card (labels : Finset (ℕ × Bool))
    (B p : ℕ) (bad : Finset ℤ) (hp : 0 < p)
    (hupper : ∀ l ∈ labels, l.1 < B*p)
    (hbad : ∀ l ∈ labels, ((l.1 % p : ℕ) : ℤ) ∈ bad) :
    labels.card ≤ 2*B*bad.card := by
  classical
  have hc : labels.card ≤ ((Finset.range B) ×ˢ (bad ×ˢ (Finset.univ : Finset Bool))).card := by
    apply Finset.card_le_card_of_injOn (fun l : ℕ × Bool => (l.1/p,((l.1%p : ℕ) : ℤ),l.2))
    · intro l hl
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr ?_, Finset.mem_product.mpr ⟨hbad l hl,Finset.mem_univ _⟩⟩
      exact (Nat.div_lt_iff_lt_mul hp).mpr (hupper l hl)
    · intro l hl k hk he
      have hdiv : l.1/p = k.1/p := congrArg Prod.fst he
      have hmodZ : ((l.1%p : ℕ) : ℤ) = ((k.1%p : ℕ) : ℤ) := congrArg (fun z => z.2.1) he
      have hmod : l.1%p = k.1%p := by exact_mod_cast hmodZ
      have hflag : l.2 = k.2 := congrArg (fun z => z.2.2) he
      apply Prod.ext
      · have hl := Nat.mod_add_div l.1 p
        have hk := Nat.mod_add_div k.1 p
        rw [hdiv,hmod] at hl
        omega
      · exact hflag
  calc
    _ ≤ ((Finset.range B) ×ˢ (bad ×ˢ (Finset.univ : Finset Bool))).card := hc
    _ = 2*B*bad.card := by simp; ring


private theorem pivotCount_actual_extent_le (D : TranslatedArmDesign)
    (M : TranslatedArmMode) (hM : M.Covers D.shifts) (n : ℕ) :
    ((armModeMoveAt M n 1 + n + 2*armModeSuffixAt M n : ℕ) : ℚ) ≤
      (n : ℚ)*(armModeRankMove M 1+1+2*armModeRankSuffix M) := by
  have hG := Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hM 1) (Nat.cast_nonneg n))
  have hm := Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (Nat.cast_nonneg n))
  change (armModeMoveAt M n 1 : ℚ) ≤ armModeRankMove M 1*n at hG
  change (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M*n at hm
  push_cast
  nlinarith only [hG,hm]

private theorem pivotCount_pivot_label_lt (Q : ArmHigherPivotShape) (p : ℕ)
    (rowParity isRow : Bool) (w : ℕ)
    (hw : w ∈ (⟨0,Q.principalPeriods,Q.alternatingPeriods,rowParity,Q.probeDegree⟩ : TranslatedLownerPivot).labels p isRow) :
    w < (Q.principalPeriods+Q.alternatingPeriods)*p := by
  unfold TranslatedLownerPivot.labels at hw
  dsimp only at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have hi' := List.mem_range.mp hi
    simp only [Nat.zero_mul,zero_add,Nat.add_mul]
    omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
    have hi' := List.mem_range.mp hi
    simp only [Nat.zero_mul,zero_add,Nat.add_mul]
    omega

private theorem pivotCount_period_lt (n p w : ℕ) (extent : ℚ) (hn : 0 < n) (hp : 0 < p)
    (hw : (w : ℚ) < (n : ℚ)*extent) :
    w/p < ⌊extent/((p : ℚ)/n)⌋₊+1 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hdiv : ((w/p : ℕ) : ℚ)*p ≤ w := by exact_mod_cast Nat.div_mul_le_self w p
  have he : extent/((p : ℚ)/n) = (n : ℚ)*extent/p := by field_simp
  have hj : ((w/p : ℕ) : ℚ) < extent/((p : ℚ)/n) := by
    rw [he]
    apply (lt_div_iff₀ hpQ).mpr
    linarith only [hdiv,hw]
  exact Nat.lt_succ_of_le (Nat.le_floor hj.le)

private theorem pivotCount_cell_type_label (M : TranslatedArmMode) (n p : ℕ)
    (I : ArmHigherResidueCell) (border : Bool) (w : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hI : I.lo ≤ ((w%p : ℕ) : ℚ)/n ∧ ((w%p : ℕ) : ℚ)/n < I.hi) :
    let b := (w%p+n+armModeMoveAt M n 1)%2 == 1
    (w : ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p ⟨I,b,w/p,border⟩ := by
  let σ := w%p
  let b := (σ+n+armModeMoveAt M n 1)%2 == 1
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hparNat : (σ+n+armModeMoveAt M n 1)%2 = if b then 1 else 0 := by
    have hh : (σ+n+armModeMoveAt M n 1)%2 = 0 ∨
        (σ+n+armModeMoveAt M n 1)%2 = 1 := by omega
    rcases hh with hh | hh <;> simp [b,hh]
  apply (armHigher_type_labels_mem M n p ⟨I,b,w/p,border⟩ _).mpr
  refine ⟨σ,Int.natCast_nonneg _,by exact_mod_cast Nat.mod_lt w hp,?_,?_,?_,?_⟩
  · exact (by simpa only [mul_comm,Int.cast_natCast,σ] using (le_div_iff₀ hnQ).mp hI.1)
  · exact (by simpa only [mul_comm,Int.cast_natCast,σ] using (div_lt_iff₀ hnQ).mp hI.2)
  · exact_mod_cast hparNat
  · have hwNat : w = p*(w/p)+σ := (Nat.mod_add_div w p).symm.trans (Nat.add_comm _ _)
    have hwZ : (w : ℤ) = (p : ℤ)*((w/p : ℕ) : ℤ)+(σ : ℤ) := by exact_mod_cast hwNat
    change (w : ℤ)-armModeMoveAt M n 1 =
      (p : ℤ)*((w/p : ℕ) : ℤ)+(σ : ℤ)-armModeMoveAt M n 1
    rw [hwZ]
private theorem pivotCount_residual_emitted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (n : ℕ) (deleted : List ℕ) (p u : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) (I : ArmHigherResidueCell)
    (b : Bool) (j : ℕ) (border : Bool) (w : ℕ)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p%2 = 1)
    (hI : I ∈ armHigherResidueCells D M u ((p : ℚ)/n))
    (hj : j < armHigherPivotTypeRange D M ((p : ℚ)/n) Q)
    (hraw : (w : ℤ)-armModeMoveAt M n 1 ∈ armHigherTypeLabels M n p ⟨I,b,j,border⟩)
    (hlabel : (w,border) ∈ armHigherBorderedLabels D M n deleted p Q isRow)
    (hgood : ((w%p : ℕ) : ℤ) ∉ armHigherPivotCountBad D M n p deleted) :
    (⟨I,b,j,border⟩ : ArmHigherResidualType) ∈
      (if isRow then (armHigherPivotTypes D M u ((p : ℚ)/n) Q).1
       else (armHigherPivotTypes D M u ((p : ℚ)/n) Q).2) := by
  classical
  let T : ArmHigherResidualType := ⟨I,b,j,border⟩
  let g := armModeRankMove M 1
  let s := armModeRankSuffix M
  let v := (j : ℚ)*((p : ℚ)/n)+armHigherCellMid I
  let common : Prop := g ≤ v ∧ v < g+1
  let suffix : Prop := g+1 ≤ v ∧ v < g+1+2*s
  let parity := armHigherRowParity j b
  let here := decide common || (decide suffix && parity == isRow)
  let there := decide common || (decide suffix && parity != isRow)
  let own := if isRow then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2
  let opposite := if isRow then (armHigherPivotPeriods Q b).2 else (armHigherPivotPeriods Q b).1
  have hhereP : here = true ↔ (w : ℤ)-armModeMoveAt M n 1 ∈ armHigherPhysicalSide M n deleted isRow := by
    have hb : here = true ↔ common ∨ (suffix ∧ parity = isRow) := by
      simp only [here,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    apply hb.trans
    simpa only [common,suffix,and_assoc,T,g,s,v,parity] using
      (armHigherPivot_good_physical D M hM n p u deleted isRow T w hn hp hpodd hI hraw hgood).symm
  have hhereN : here = true ↔ w ∈ armHigherNativePhysicalLabels D M n deleted isRow :=
    hhereP.trans (armHigherNativePhysicalLabels_mem D M n deleted isRow w).symm
  have hthereP : there = true ↔ (w : ℤ)-armModeMoveAt M n 1 ∈ armHigherPhysicalSide M n deleted (!isRow) := by
    have hne : (parity != isRow) = (parity == !isRow) := by cases parity <;> cases isRow <;> rfl
    have hb : there = true ↔ common ∨ (suffix ∧ parity = !isRow) := by
      simp only [there,hne,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    apply hb.trans
    simpa only [common,suffix,and_assoc,T,g,s,v,parity] using
      (armHigherPivot_good_physical D M hM n p u deleted (!isRow) T w hn hp hpodd hI hraw hgood).symm
  have hthereN : there = true ↔ w ∈ armHigherNativePhysicalLabels D M n deleted (!isRow) :=
    hthereP.trans (armHigherNativePhysicalLabels_mem D M n deleted (!isRow) w).symm
  have hownN : own.contains j = true ↔ w ∈ armHigherBorderedPivotLabels M n p Q isRow :=
    List.contains_iff_mem.trans (armHigherBorderedPivotLabels_type_mem M n p Q isRow T w hp hpodd hraw).symm
  have hoppN : opposite.contains j = true ↔ w ∈ armHigherBorderedPivotLabels M n p Q (!isRow) := by
    have hm := (armHigherBorderedPivotLabels_type_mem M n p Q (!isRow) T w hp hpodd hraw).symm
    apply List.contains_iff_mem.trans
    cases isRow <;>
      simpa only [opposite,T,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] using hm
  apply pivotCount_emit_type D M u ((p : ℚ)/n) Q isRow I b j border hI hj
  change if border then (opposite.contains j && !there) = true else (here && !(own.contains j)) = true
  cases border
  · have hnative : w ∈ armHigherNativePhysicalLabels D M n deleted isRow ∧
        w ∉ armHigherBorderedPivotLabels M n p Q isRow := by
      simpa [armHigherBorderedLabels,translatedLownerResidual] using hlabel
    have hhere := hhereN.mpr hnative.1
    have hown : own.contains j = false := by
      cases hc : own.contains j
      · rfl
      · exact False.elim (hnative.2 (hownN.mp hc))
    simpa only [Bool.false_eq_true,ite_false,hhere,hown,Bool.not_false,Bool.and_self]
  · have hnative : w ∈ armHigherBorderedPivotLabels M n p Q (!isRow) ∧
        w ∉ armHigherNativePhysicalLabels D M n deleted (!isRow) := by
      simpa [armHigherBorderedLabels,translatedLownerResidual] using hlabel
    have hopp := hoppN.mpr hnative.1
    have hthere : there = false := by
      cases hc : there
      · rfl
      · exact False.elim (hnative.2 (hthereN.mp hc))
    simpa only [ite_true,hopp,hthere,Bool.not_false,Bool.and_self]

private theorem pivotCount_residual_period_lt (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) (w : ℕ) (border : Bool)
    (hn : 0 < n) (hp : 0 < p)
    (hlabel : (w,border) ∈ armHigherBorderedLabels D M n deleted p Q isRow) :
    w/p < armHigherPivotTypeRange D M ((p : ℚ)/n) Q := by
  change w/p < max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  cases border
  · have hnative : w ∈ armHigherNativePhysicalLabels D M n deleted isRow ∧
        w ∉ armHigherBorderedPivotLabels M n p Q isRow := by
      simpa [armHigherBorderedLabels,translatedLownerResidual] using hlabel
    have hphys := (armHigherNativePhysicalLabels_mem D M n deleted isRow w).mp hnative.1
    have hwt : (w : ℤ)-armModeMoveAt M n 1 < (n : ℤ)+2*armModeSuffixAt M n := by
      rcases (armHigher_physical_side_mem M n deleted isRow _).mp hphys with hc | hs
      · have hm0 := Int.natCast_nonneg (armModeSuffixAt M n)
        omega
      · exact hs.2.1
    have hwZ : (w : ℤ) < ((armModeMoveAt M n 1+n+2*armModeSuffixAt M n : ℕ) : ℤ) := by
      push_cast
      omega
    have hwQ : (w : ℚ) < ((armModeMoveAt M n 1+n+2*armModeSuffixAt M n : ℕ) : ℚ) := by exact_mod_cast hwZ
    have hperiod := pivotCount_period_lt n p w (armModeRankMove M 1+1+2*armModeRankSuffix M) hn hp
      (hwQ.trans_le (pivotCount_actual_extent_le D M hM n))
    exact hperiod.trans_le (le_max_left _ _)
  · have hnative : w ∈ armHigherBorderedPivotLabels M n p Q (!isRow) ∧
        w ∉ armHigherNativePhysicalLabels D M n deleted (!isRow) := by
      simpa [armHigherBorderedLabels,translatedLownerResidual] using hlabel
    have hupper := pivotCount_pivot_label_lt Q p ((n+armModeMoveAt M n 1)%2 == 0) (!isRow) w hnative.1
    exact ((Nat.div_lt_iff_lt_mul hp).mpr hupper).trans_le (le_max_right _ _)

/-- Every actual residual role outside the fixed bad residues is retained
by the native classifier at its unique emitted A2 type. -/
theorem armHigherPivot_retained_of_good (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) (label : ℕ × Bool)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p%2 = 1)
    (hlabel : label ∈ armHigherBorderedLabels D M n deleted p Q isRow)
    (hgood : ((label.1%p : ℕ) : ℤ) ∉ armHigherPivotCountBad D M n p deleted) :
    ∃ a, armHigherBorderedTypeIndex D M n deleted p Q isRow label = some a := by
  classical
  obtain ⟨w,border⟩ := label
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  let r : ℚ := ((w%p : ℕ) : ℚ)/n
  let b := (w%p+n+armModeMoveAt M n 1)%2 == 1
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : 0 < x := div_pos hpQ hnQ
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hnQ.le
  have hrx : r < x := (div_lt_div_iff_of_pos_right hnQ).mpr (by exact_mod_cast Nat.mod_lt w hp)
  obtain ⟨I,hI,hIr⟩ := armHigherResidueCells_cover D M u hx r hr0 hrx
  have hraw := pivotCount_cell_type_label M n p I border w hn hp hIr
  have hj := pivotCount_residual_period_lt D M hM n deleted p Q isRow w border hn hp hlabel
  have hT := pivotCount_residual_emitted D M hM n deleted p u Q isRow I b (w/p) border w
    hn hp hpodd hI hj hraw hlabel hgood
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp hT
  refine ⟨a,(armHigherPivotTypeIndex_iff D M n deleted p Q isRow (w,border) a hn hp).mpr
    ⟨hgood,?_,?_⟩⟩
  · rw [ha]
  · rw [ha]
    exact hraw

private theorem pivotCount_indexed_none_count {α : Type*} [DecidableEq α]
    (xs : List (ℕ × Bool)) (d : ℕ) (hd : xs.length = d)
    (classify : (ℕ × Bool) → Option α) (B p : ℕ) (bad : Finset ℤ)
    (hp : 0 < p) (hnodup : xs.Nodup)
    (hupper : ∀ l ∈ xs, l.1 < B*p)
    (hbad : ∀ l ∈ xs, classify l = none → ((l.1%p : ℕ) : ℤ) ∈ bad) :
    ((Finset.univ : Finset (Fin d)).filter (fun i => classify (xs.getD i.val (0,false)) = none)).card ≤
      2*B*bad.card := by
  classical
  let labels := xs.toFinset.filter fun l => classify l = none
  have hu (l : ℕ × Bool) (hl : l ∈ labels) : l.1 < B*p :=
    hupper l (List.mem_toFinset.mp (Finset.mem_filter.mp hl).1)
  have hb (l : ℕ × Bool) (hl : l ∈ labels) : ((l.1%p : ℕ) : ℤ) ∈ bad :=
    hbad l (List.mem_toFinset.mp (Finset.mem_filter.mp hl).1) (Finset.mem_filter.mp hl).2
  have hg := pivotCount_bad_grid_card labels B p bad hp hu hb
  have hi := pivotCount_index_card xs d hd (0,false) (fun l => classify l = none) hnodup
  exact hi.trans_le hg
set_option maxHeartbeats 2000000 in
/-- Unclassified actual roles lie in at most two roles per bounded period
and per bad residue. The cardinality is uniform in the native rank. -/
theorem armHigherPivot_none_count (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M.Covers D.shifts) (n : ℕ) (deleted : List ℕ) (p : ℕ)
    (Q : ArmHigherPivotShape) (isRow : Bool) (d : ℕ)
    (hd : (armHigherBorderedLabels D M n deleted p Q isRow).length = d)
    (hn : 0 < n) (hp : 0 < p) (hpodd : p%2 = 1) (hdel : deleted.length ≤ D.depth)
    (B : ℕ)
    (hphysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B)
    (hpivot : Q.principalPeriods+Q.alternatingPeriods ≤ B) :
    ((Finset.univ : Finset (Fin d)).filter (fun i =>
      armHigherBorderedTypeIndex D M n deleted p Q isRow
        ((armHigherBorderedLabels D M n deleted p Q isRow).getD i.val (0,false)) = none)).card ≤
      2*B*(D.depth+54) := by
  classical
  let xs := armHigherBorderedLabels D M n deleted p Q isRow
  let classify := armHigherBorderedTypeIndex D M n deleted p Q isRow
  let bad := armHigherPivotCountBad D M n p deleted
  have hrange : armHigherPivotTypeRange D M ((p : ℚ)/n) Q ≤ B := max_le hphysical hpivot
  have hupper (l : ℕ × Bool) (hl : l ∈ xs) : l.1 < B*p := by
    obtain ⟨w,border⟩ := l
    have hj := pivotCount_residual_period_lt D M hM n deleted p Q isRow w border hn hp hl
    exact (Nat.div_lt_iff_lt_mul hp).mp (hj.trans_le hrange)
  have hbad (l : ℕ × Bool) (hl : l ∈ xs) (hNone : classify l = none) :
      ((l.1%p : ℕ) : ℤ) ∈ bad := by
    by_contra hgood
    obtain ⟨a,ha⟩ := armHigherPivot_retained_of_good D M hM n deleted p Q isRow l hn hp hpodd hl hgood
    change classify l = some a at ha
    have he := hNone.symm.trans ha
    exact Option.some_ne_none a he.symm
  have hc := pivotCount_indexed_none_count xs d hd classify B p bad hp
    (armHigherBorderedLabels_nodup D M n deleted p Q isRow) hupper hbad
  have hres := hc.trans (Nat.mul_le_mul_left (2*B) (armHigherPivot_bad_card D M n p deleted hdel))
  apply le_trans ?_ hres
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
/-- A retained type weight; an unclassified strip contributes zero. -/
def armHigherPivotCountWeight {d m : ℕ} (weight : Fin m → ℤ)
    (types : Fin d → Option (Fin m)) (i : Fin d) : ℤ :=
  ((types i).map weight).getD 0

theorem armHigherPivot_retained_weighted_count
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (isRow : Bool)
    (d : ℕ) (hd : (armHigherBorderedLabels D M n deleted p Q isRow).length = d)
    (hn : 0 < n) (hp : p.Prime) (hpodd : p%2 = 1)
    (hdel : deleted.length ≤ D.depth) (hvalid : ∀ t ∈ deleted, t < n) :
    let ts := if isRow then (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).1
      else (armHigherPivotTypes D M (p%armConductor D) ((p : ℚ)/n) Q).2
    let types := fun i : Fin d => armHigherBorderedTypeIndex D M n deleted p Q isRow
      ((armHigherBorderedLabels D M n deleted p Q isRow).getD i.val (0,false))
    ∀ (weight : Fin ts.length → ℤ) (W : ℕ), (∀ a, |weight a| ≤ (W : ℤ)) →
      |(∑ i : Fin d, (armHigherPivotCountWeight weight types i : ℝ)) -
        (n : ℝ)*(∑ a : Fin ts.length, (armHigherTypeMass (ts.get a) : ℝ)*(weight a : ℝ))| ≤
        ((armHigherResidualCountError D M+D.depth+54 : ℕ) : ℝ)*(ts.length : ℝ)*W := by
  classical
  intro ts types weight W hweight
  let C := armHigherResidualCountError D M+D.depth+54
  let counted (a : Fin ts.length) := armHigherPivotTypeGoodCount D M n deleted p isRow (ts.get a)
  have hgroup : (∑ i : Fin d, (armHigherPivotCountWeight weight types i : ℝ)) =
      ∑ a : Fin ts.length, (counted a : ℝ)*(weight a : ℝ) := by
    have hh := pivotCount_option_sum (R := ℝ) types
      (fun o => (((o.map weight).getD 0 : ℤ) : ℝ))
    simp only [Option.map_none,Option.getD_none,Int.cast_zero,mul_zero,zero_add,
      Option.map_some,Option.getD_some] at hh
    refine hh.trans ?_
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun z : ℕ => (z : ℝ)*(weight a : ℝ))
      (armHigherPivotType_fibre_count D M n deleted p Q isRow d hd a hn hp.pos hpodd)
  have hsingle (a : Fin ts.length) :
      |(counted a : ℝ)-(n : ℝ)*(armHigherTypeMass (ts.get a) : ℝ)| ≤ (C : ℝ) := by
    have hh := armHigherPivot_good_type_count D hD M hM n p (p%armConductor D) deleted hn hp hdel hvalid
      Q isRow (ts.get a) (List.get_mem ts a)
    simpa only [counted,C,Nat.cast_add,Nat.cast_ofNat] using hh
  have hweightR (a : Fin ts.length) : |(weight a : ℝ)| ≤ (W : ℝ) := by exact_mod_cast hweight a
  have herr := pivotCount_indexed_error
    (fun a : Fin ts.length => (counted a : ℝ))
    (fun a : Fin ts.length => (n : ℝ)*(armHigherTypeMass (ts.get a) : ℝ))
    (fun a : Fin ts.length => (weight a : ℝ))
    (C : ℝ) (W : ℝ) (Nat.cast_nonneg C) hsingle hweightR
  have heq : (n : ℝ)*(∑ a : Fin ts.length, (armHigherTypeMass (ts.get a) : ℝ)*(weight a : ℝ)) =
      ∑ a : Fin ts.length, ((n : ℝ)*(armHigherTypeMass (ts.get a) : ℝ))*(weight a : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hgroup,heq]
  exact herr.trans_eq (by ring)

private theorem pivotCount_option_default {d m : ℕ} (types : Fin d → Option (Fin m))
    (weight : Fin m → ℤ) (fallback : ℤ) :
    (∑ i, ((types i).map weight).getD fallback) =
      (((Finset.univ : Finset (Fin d)).filter (fun i => types i = none)).card : ℤ)*fallback +
      (∑ i, ((types i).map weight).getD 0) := by
  classical
  have h1 := pivotCount_option_sum (R := ℤ) types (fun o => (o.map weight).getD fallback)
  have h0 := pivotCount_option_sum (R := ℤ) types (fun o => (o.map weight).getD 0)
  simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,mul_zero,zero_add] at h1 h0
  rw [h1,h0]

private theorem pivotCount_assignment_sum {d r c : ℕ} (h : ℕ) (ur uc : List ℕ)
    (rowType : Fin d → Option (Fin r)) (colType : Fin d → Option (Fin c)) :
    (h : ℤ)*d - (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ)) -
      (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ)) =
    (∑ i, armHigherPivotCountWeight (fun a => (h : ℤ)-(ur.getD a.val 0 : ℤ)) rowType i) +
      (∑ i, armHigherPivotCountWeight (fun a => -(uc.getD a.val 0 : ℤ)) colType i) -
      (((Finset.univ : Finset (Fin d)).filter (fun i => colType i = none)).card : ℤ)*h := by
  classical
  have hr : (∑ i, armHigherPivotCountWeight (fun a => (h : ℤ)-(ur.getD a.val 0 : ℤ)) rowType i) =
      (h : ℤ)*d - (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ)) := by
    calc
      _ = ∑ i, ((h : ℤ)-(armHigherPivotCountPotential h ur rowType i : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _
        cases ht : rowType i <;> simp [armHigherPivotCountWeight,armHigherPivotCountPotential,ht]
      _ = _ := by
        simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  have hc : (∑ i, -(armHigherPivotCountPotential h uc colType i : ℤ)) =
      (∑ i, armHigherPivotCountWeight (fun a => -(uc.getD a.val 0 : ℤ)) colType i) -
      (((Finset.univ : Finset (Fin d)).filter (fun i => colType i = none)).card : ℤ)*h := by
    have hpoint : (∑ i, -(armHigherPivotCountPotential h uc colType i : ℤ)) =
        ∑ i, ((colType i).map (fun a => -(uc.getD a.val 0 : ℤ))).getD (-(h : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      cases ht : colType i <;> simp [armHigherPivotCountPotential,ht]
    rw [hpoint,pivotCount_option_default]
    change _ = (∑ i, ((colType i).map (fun a => -(uc.getD a.val 0 : ℤ))).getD 0) - _
    ring
  simp only [Finset.sum_neg_distrib] at hc
  rw [← hr,sub_eq_add_neg,hc]
  ring

set_option maxHeartbeats 1200000 in
private theorem pivotCount_assignment_count
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) (Q : ArmHigherPivotShape) (B : ℕ) (ur uc : List ℕ)
    (hn : 0 < n) (hp : p.Prime) (hpodd : p%2 = 1)
    (hdel : deleted.length ≤ D.depth) (hvalid : ∀ t ∈ deleted, t < n)
    (hFeasible : armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc)
    (hphysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B)
    (hpivot : Q.principalPeriods+Q.alternatingPeriods ≤ B)
    (hsquare : (armHigherBorderedLabels D M n deleted p Q false).length =
      (armHigherBorderedLabels D M n deleted p Q true).length)
    (hdim : (armNativeFrame D M n deleted (0 : ℚ)).n ≤ n+armModeSuffixAt M n) :
    let h := armHigherOrder D+1
    let N := (armNativeFrame D M n deleted (0 : ℚ)).n
    let d := (armHigherBorderedLabels D M n deleted p Q true).length
    let rowType := armHigherBorderedRowType D M n deleted p Q
    let colType := armHigherBorderedColType D M n deleted p Q;
    -(n : ℝ)*(armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) Q ur uc : ℝ) -
      (armHigherPivotCountDebit D M B : ℝ) ≤
      (↑(-(h : ℤ)*N+(h : ℤ)*d-
        (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ))-
        (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ))) : ℝ) := by
  classical
  intro h N d rowType colType
  let u := p%armConductor D
  let x : ℚ := (p : ℚ)/n
  let rows := (armHigherPivotTypes D M u x Q).1
  let cols := (armHigherPivotTypes D M u x Q).2
  let wr : Fin rows.length → ℤ := fun a => (h : ℤ)-(ur.getD a.val 0 : ℤ)
  let wc : Fin cols.length → ℤ := fun a => -(uc.getD a.val 0 : ℤ)
  let Ar : ℝ := ∑ i : Fin d, (armHigherPivotCountWeight wr rowType i : ℝ)
  let Ac : ℝ := ∑ i : Fin d, (armHigherPivotCountWeight wc colType i : ℝ)
  let Sr : ℝ := ∑ a : Fin rows.length, (armHigherTypeMass (rows.get a) : ℝ)*(wr a : ℝ)
  let Sc : ℝ := ∑ a : Fin cols.length, (armHigherTypeMass (cols.get a) : ℝ)*(wc a : ℝ)
  let C : ℝ := ((armHigherResidualCountError D M+D.depth+54 : ℕ) : ℝ)
  let K := ((Finset.univ : Finset (Fin d)).filter fun i => colType i = none).card
  let w : ℤ := -(h : ℤ)*N+(h : ℤ)*d-
    (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ))-
    (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ))
  have hmode : M.Covers D.shifts := hD.2.2.2.2.2 M hM
  have hpot := armHigherPivot_potential_bounds D M u x Q ur uc hFeasible
  have hwr : ∀ a, |wr a| ≤ (h : ℤ) := hpot.1
  have hwc : ∀ a, |wc a| ≤ (h : ℤ) := hpot.2
  have hr := armHigherPivot_retained_weighted_count D hD M hM n deleted p Q true d rfl
    hn hp hpodd hdel hvalid wr h hwr
  have hc := armHigherPivot_retained_weighted_count D hD M hM n deleted p Q false d hsquare
    hn hp hpodd hdel hvalid wc h hwc
  change |Ar-(n : ℝ)*Sr| ≤ C*(rows.length : ℝ)*(h : ℝ) at hr
  change |Ac-(n : ℝ)*Sc| ≤ C*(cols.length : ℝ)*(h : ℝ) at hc
  have hk : K ≤ 2*B*(D.depth+54) := armHigherPivot_none_count D M hmode n deleted p Q false d
    hsquare hn hp.pos hpodd hdel B hphysical hpivot
  have hsum := pivotCount_assignment_sum h ur uc rowType colType
  change (h : ℤ)*d-(∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ))-
    (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ)) =
    (∑ i, armHigherPivotCountWeight wr rowType i)+(∑ i, armHigherPivotCountWeight wc colType i)-(K : ℤ)*h at hsum
  have hwZ : w = -(h : ℤ)*N+
      ((∑ i, armHigherPivotCountWeight wr rowType i)+(∑ i, armHigherPivotCountWeight wc colType i)-(K : ℤ)*h) := by
    dsimp only [w]
    linarith only [hsum]
  have hwR : (w : ℝ) = -(h : ℝ)*N+Ar+Ac-(K : ℝ)*h := by
    rw [hwZ]
    push_cast
    dsimp only [Ar,Ac]
    ring
  have hrange : armHigherPivotTypeRange D M x Q ≤ B := max_le hphysical hpivot
  have hrl := armHigherPivotTypes_length_le D M u x Q true
  have hcl := armHigherPivotTypes_length_le D M u x Q false
  change rows.length ≤ 20*armHigherPivotTypeRange D M x Q at hrl
  change cols.length ≤ 20*armHigherPivotTypeRange D M x Q at hcl
  have hrlen : (rows.length : ℝ) ≤ 20*(B : ℝ) := by exact_mod_cast hrl.trans (Nat.mul_le_mul_left 20 hrange)
  have hclen : (cols.length : ℝ) ≤ 20*(B : ℝ) := by exact_mod_cast hcl.trans (Nat.mul_le_mul_left 20 hrange)
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hCH : 0 ≤ C*(h : ℝ) := mul_nonneg hC0 h0
  have her := mul_le_mul_of_nonneg_right hrlen hCH
  have hec := mul_le_mul_of_nonneg_right hclen hCH
  have hkR : (K : ℝ) ≤ 2*(B : ℝ)*((D.depth+54 : ℕ) : ℝ) := by exact_mod_cast hk
  have hkh := mul_le_mul_of_nonneg_right hkR h0
  have hsmall : ((D.depth+54 : ℕ) : ℝ) ≤ C := by
    dsimp only [C]
    push_cast
    have he0 := Nat.cast_nonneg (α := ℝ) (armHigherResidualCountError D M)
    linarith only [he0]
  have hks := mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB0) h0)
  have htotal : C*(rows.length : ℝ)*h+C*(cols.length : ℝ)*h+(K : ℝ)*h ≤ 42*(h : ℝ)*B*C := by
    nlinarith only [her,hec,hkh,hks]
  have hdebitEq : (armHigherPivotCountDebit D M B : ℝ) = 100*(h : ℝ)*B*(C+1) := by
    simp only [armHigherPivotCountDebit,h,C,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  have hdebit : 42*(h : ℝ)*B*C ≤ (armHigherPivotCountDebit D M B : ℝ) := by
    rw [hdebitEq]
    have hHB := mul_nonneg h0 hB0
    have hHBC := mul_nonneg hHB hC0
    nlinarith only [hHB,hHBC]
  have hN0 : (N : ℝ) ≤ (n : ℝ)+armModeSuffixAt M n := by exact_mod_cast hdim
  have hsFloor := Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hmode).le (Nat.cast_nonneg n))
  change (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M*n at hsFloor
  have hsR : (armModeSuffixAt M n : ℝ) ≤ (armModeRankSuffix M : ℝ)*n := by exact_mod_cast hsFloor
  have hNbound : (N : ℝ) ≤ (n : ℝ)*(1+(armModeRankSuffix M : ℝ)) := by linarith only [hN0,hsR]
  have hnormalize : -(n : ℝ)*h*(1+(armModeRankSuffix M : ℝ)) ≤ -(h : ℝ)*N := by
    have hh := mul_le_mul_of_nonneg_left hNbound h0
    nlinarith only [hh]
  let raw : ℚ := ((armHigherOrder D : ℚ)+1)*
    (1+armModeRankSuffix M-(∑ a : Fin rows.length, armHigherTypeMass (rows.get a)))+
    (∑ a : Fin rows.length, armHigherTypeMass (rows.get a)*(ur.getD a.val 0 : ℚ))+
    (∑ a : Fin cols.length, armHigherTypeMass (cols.get a)*(uc.getD a.val 0 : ℚ))
  have hchargeQ : raw ≤ armHigherPivotCharge D M u x Q ur uc := by
    rw [armHigherPivotCharge_indexed D M u x Q ur uc hFeasible]
    exact le_max_right _ _
  have hchargeR : (raw : ℝ) ≤ (armHigherPivotCharge D M u x Q ur uc : ℝ) := by exact_mod_cast hchargeQ
  have hrawEq : (raw : ℝ) = (h : ℝ)*(1+(armModeRankSuffix M : ℝ))-(Sr+Sc) := by
    dsimp only [raw,Sr,Sc,wr,wc]
    push_cast
    simp only [mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    dsimp only [h]
    push_cast
    ring_nf
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [hrawEq] at hchargeR
  have hscore := mul_le_mul_of_nonneg_left hchargeR (Nat.cast_nonneg (α := ℝ) n)
  have hlowR := (abs_le.mp hr).1
  have hlowC := (abs_le.mp hc).1
  change -(n : ℝ)*(armHigherPivotCharge D M u x Q ur uc : ℝ)-(armHigherPivotCountDebit D M B : ℝ) ≤ (w : ℝ)
  rw [hwR]
  nlinarith only [hlowR,hlowC,hnormalize,hscore,htotal,hdebit]

/-- The explicit count debit converts the actual bordered assignment and
native normalization into the A2 pivot charge, for any admitted shape. -/
theorem armHigherPivot_count_native (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (n p : ℕ) [Fact p.Prime]
    (deleted : List ℕ) (hn : 0 < n) (hpodd : p%2 = 1)
    (hdel : deleted.length ≤ D.depth) (hvalid : ∀ t ∈ deleted, t < n)
    (Q : ArmHigherPivotShape) (B : ℕ) (ur uc : List ℕ)
    (hAdmit : armHigherPivotAdmitted D M (p%armConductor D) ((p : ℚ)/n) Q)
    (hFeasible : armHigherFeasible D M (p%armConductor D) ((p : ℚ)/n) Q ur uc)
    (hphysical : ⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/((p : ℚ)/n)⌋₊+1 ≤ B)
    (hpivot : Q.principalPeriods+Q.alternatingPeriods ≤ B) :
    let h := armHigherOrder D+1
    let N := (armNativeFrame D M n deleted (0 : ℚ)).n
    let d := (armHigherBorderedLabels D M n deleted p Q true).length
    let A := armHigherBorderedMatrix D M n deleted p Q (betaGaussX p)
    let rowType := armHigherBorderedRowType D M n deleted p Q
    let colType := armHigherBorderedColType D M n deleted p Q;
    (armHigherBorderedLabels D M n deleted p Q false).length = d →
    N ≤ n+armModeSuffixAt M n →
    (↑((h : ℤ)*d-(∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ))-
      (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ))) : WithTop ℤ) ≤
      GaussField.gaussVal p Unit A.det →
    ((↑(-((h*N : ℕ) : ℤ)) : WithTop ℤ)+GaussField.gaussVal p Unit A.det ≤
      armNativeValuation D M n deleted p) →    ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
      -(n : ℝ)*(armHigherPivotCharge D M (p%armConductor D) ((p : ℚ)/n) Q ur uc : ℝ)-
        (armHigherPivotCountDebit D M B : ℝ) ≤ w := by
  classical
  intro h N d A rowType colType hsquare hdim hassign hnative
  let w : ℤ := -(h : ℤ)*N+(h : ℤ)*d-
    (∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ))-
    (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ))
  have hwEq : w = -((h*N : ℕ) : ℤ)+
      ((h : ℤ)*d-(∑ i, (armHigherPivotCountPotential h ur rowType i : ℤ))-
        (∑ i, (armHigherPivotCountPotential h uc colType i : ℤ))) := by
    dsimp only [w]
    simp only [Nat.cast_mul]
    ring
  have hwVal : (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p := by
    have hh := add_le_add_left hassign (↑(-((h*N : ℕ) : ℤ)) : WithTop ℤ)
    rw [hwEq]
    simpa only [WithTop.coe_add,add_comm] using hh.trans (by simpa only [add_comm] using hnative)
  refine ⟨w,hwVal,?_⟩
  exact pivotCount_assignment_count D hD M hM n deleted p Q B ur uc hn (Fact.out : p.Prime)
    hpodd hdel hvalid hFeasible hphysical hpivot hsquare hdim

#print axioms pivotCount_assignment_count
#print axioms armHigherPivot_count_native

#print axioms armHigherResidueCells_length_le
#print axioms armHigherPivotTypes_length_le
#print axioms armHigherPivot_weighted_count
#print axioms armHigherPivotCharge_indexed
#print axioms armHigherPivot_potential_bounds
#print axioms armHigherPivot_bad_card
#print axioms armHigherPivot_type_bad_card
#print axioms armHigherPivot_good_type_count
#print axioms armHigherResidueCells_nodup
#print axioms armHigherPivotTypes_nodup
#print axioms armHigherResidueCells_clip_sum
#print axioms armHigherClipCell_bounds
#print axioms armHigherClipCell_width
#print axioms armHigherResidueCells_clip_mass_sum
#print axioms armHigherPivotTypeLabels_unique
#print axioms armHigherPivotTypeIndex_iff
#print axioms armHigherNativePhysicalLabels_mem
#print axioms armHigherPivotNative_period_mem
#print axioms armHigherBorderedPivotLabels_type_mem
#print axioms armHigherPivotType_period_role
#print axioms armHigherBorderedLabels_nodup
#print axioms armHigherBorderedLabels_type_mem
#print axioms armHigherPivotType_fibre_count
#print axioms armHigherResidueCells_cover
#print axioms armHigherPivot_good_physical
#print axioms pivotCount_option_sum
#print axioms pivotCount_indexed_error
#print axioms pivotCount_emit_type
#print axioms pivotCount_bad_grid_card
#print axioms pivotCount_cell_type_label
#print axioms pivotCount_residual_emitted
#print axioms armHigherPivot_retained_of_good
#print axioms armHigherPivot_none_count
#print axioms armHigherPivot_retained_weighted_count
#print axioms pivotCount_assignment_sum

end CatalanCore.Uniform.Content.Generic.UR







