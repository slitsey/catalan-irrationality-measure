module

import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCharge
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotCount
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldWeight
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- The interval E in the scalar fold, in translated common-rank coordinates. -/
def armFoldChargeInterval (M : TranslatedArmMode) (x : ℚ) : ℚ × ℚ :=
  let s := armModeRankSuffix M
  let c := 1 + armModeRankMove M 1
  let k := ⌊2 * s / x⌋
  let small := 2 * s - (k : ℚ) * x
  if k % 2 = 0 then (c, c + small) else (c + small, c + x)

/-- Its four half-period intersection masses, with both parity orientations combined. -/
def armFoldChargeMass (M : TranslatedArmMode) (x : ℚ) (i : Fin 4) : ℚ :=
  let E := armFoldChargeInterval M x
  let base := (⌊(1 + armModeRankMove M 1) / x⌋ : ℚ) * x
  let lo := base + (i.val : ℚ) * x / 2
  let hi := base + ((i.val : ℚ) + 1) * x / 2
  max 0 (min E.2 hi - max E.1 lo)

/-- One source weight form evaluated on the four explicit masses. -/
def armFoldChargeLine (M : TranslatedArmMode) (x : ℚ) (weight : Fin 4 → ℕ) : ℚ :=
  let E := armFoldChargeInterval M x
  3 * (1 + armModeRankSuffix M + armModeRankMove M 1) - (3 / 2) * (E.2 - E.1) +
    ∑ i : Fin 4, (weight i : ℚ) * armFoldChargeMass M x i

/-- Choose the anchor period as in Paper II rows2(iii); preferred is the
source form's anchor when E meets both periods. -/
def armFoldChargeAnchor (M : TranslatedArmMode) (x : ℚ) (preferred : ℕ) : ℕ :=
  let j := ⌊(1 + armModeRankMove M 1) / x⌋₊
  let E := armFoldChargeInterval M x
  if E.2 ≤ ((j + 1 : ℕ) : ℚ) * x then j
  else if ((j + 1 : ℕ) : ℚ) * x ≤ E.1 then j + 1
  else j + preferred

/-- The explicit label potential. Virtual-prefix labels cost three. The
even tail is folded before testing E and the selected anchor period. -/
def armFoldChargePotential (M : TranslatedArmMode) (x : ℚ)
    (weight : Fin 4 → ℕ) (anchor : ℕ) (T : ArmHigherResidualType) : ℕ :=
  let Q := armHigherFoldShape M x
  let mid := armHigherCellMid T.cell
  let node := (T.period : ℚ) * x + mid
  let period := if Q.principalPeriods + Q.alternatingPeriods ≤ T.period
    then T.period - Q.alternatingPeriods else T.period
  let folded := (period : ℚ) * x + mid
  let E := armFoldChargeInterval M x
  let first := ⌊(1 + armModeRankMove M 1) / x⌋₊
  let half := if mid < x / 2 then 0 else 1
  let index : Fin 4 := ⟨(2 * (period - first) + half) % 4, Nat.mod_lt _ (by decide)⟩
  if node < armModeRankMove M 1 then 3
  else if E.1 ≤ folded ∧ folded < E.2 then weight index
  else if period = anchor then 1 else 2

/-- The row and column lists are computed from the A2 residual types. -/
def armFoldChargePotentials (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (weight : Fin 4 → ℕ) (anchor : ℕ) : List ℕ × List ℕ :=
  let ts := armHigherPivotTypes D M u x (armHigherFoldShape M x)
  (ts.1.map (armFoldChargePotential M x weight anchor),
    ts.2.map (armFoldChargePotential M x weight anchor))

private theorem foldChargePotential_le (M : TranslatedArmMode) (x : ℚ)
    (weight : Fin 4 → ℕ) (anchor : ℕ) (T : ArmHigherResidualType)
    (hw : ∀ i, weight i ≤ 3) : armFoldChargePotential M x weight anchor T ≤ 3 := by
  unfold armFoldChargePotential
  dsimp only
  split_ifs <;> first | exact hw _ | decide

private theorem foldChargeInterval_bounds (M : TranslatedArmMode) {x : ℚ} (hx : 0 < x) :
    let c := 1 + armModeRankMove M 1
    let E := armFoldChargeInterval M x
    c ≤ E.1 ∧ E.1 ≤ E.2 ∧ E.2 ≤ c + x := by
  let s := armModeRankSuffix M
  let k := ⌊2 * s / x⌋
  have hlo := (le_div_iff₀ hx).mp (Int.floor_le (2 * s / x))
  have hhi := (div_lt_iff₀ hx).mp (Int.lt_floor_add_one (2 * s / x))
  have hsmall₀ : 0 ≤ 2 * s - (k : ℚ) * x := by dsimp only [k]; linarith only [hlo]
  have hsmall₁ : 2 * s - (k : ℚ) * x ≤ x := by dsimp only [k]; nlinarith only [hhi]
  dsimp only [armFoldChargeInterval]
  split_ifs <;> dsimp only <;> dsimp only [s, k] at hsmall₀ hsmall₁ <;>
    constructor <;> first | constructor <;> linarith only [hsmall₀, hsmall₁, hx] |
      linarith only [hsmall₀, hsmall₁, hx]

private theorem foldChargeMass_nonneg (M : TranslatedArmMode) (x : ℚ) (i : Fin 4) :
    0 ≤ armFoldChargeMass M x i := le_max_left _ _

private theorem foldChargeLine_pos (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hFold : armHigherFoldGuard D M u x) (weight : Fin 4 → ℕ) :
    0 < armFoldChargeLine M x weight := by
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hx : 0 < x := hFold.1.2.2.1
  have hs := armModeRankSuffix_pos M hM
  have hg := armModeRankMove_nonneg M hM 1
  have hxhi : x < 2 * armModeRankSuffix M := hFold.2.2.2.1
  obtain ⟨hlo, hwidth, hhi⟩ := foldChargeInterval_bounds M hx
  have hlen : (armFoldChargeInterval M x).2 - (armFoldChargeInterval M x).1 ≤ x := by
    linarith only [hlo, hhi]
  have hsum : 0 ≤ ∑ i : Fin 4, (weight i : ℚ) * armFoldChargeMass M x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (foldChargeMass_nonneg M x i)
  unfold armFoldChargeLine
  dsimp only
  linarith only [hg, hs, hxhi, hlen, hsum]

private theorem foldChargeOverlap_cumulative (lo hi l r : ℚ) (hlr : l ≤ r) :
    max 0 (min hi r - max lo l) =
      max 0 (min hi r - lo) - max 0 (min hi l - lo) := by
  by_cases hl : l ≤ lo
  · have hmin : min hi l - lo ≤ 0 := sub_nonpos.mpr ((min_le_right _ _).trans hl)
    rw [max_eq_left hl, max_eq_left hmin, sub_zero]
  · have hlo : lo ≤ l := (le_of_not_ge hl)
    rw [max_eq_right hlo]
    by_cases hh : hi ≤ l
    · rw [min_eq_left (hh.trans hlr), min_eq_left hh,
        max_eq_left (sub_nonpos.mpr hh), sub_self]
    · have hlhi : l ≤ hi := le_of_not_ge hh
      have hmin : l ≤ min hi r := le_min hlhi hlr
      rw [min_eq_right hlhi, max_eq_right (sub_nonneg.mpr hmin),
        max_eq_right (sub_nonneg.mpr (hlo.trans hmin)),
        max_eq_right (sub_nonneg.mpr hlo)]
      ring

private theorem foldChargeLine_unit (M : TranslatedArmMode) (x : ℚ) (q : Fin 2) :
    armFoldChargeLine M x (armHigherFoldUnitWeight q) =
      3 * (1 + armModeRankSuffix M + armModeRankMove M 1) -
        (3 / 2) * ((armFoldChargeInterval M x).2 - (armFoldChargeInterval M x).1) +
      (if q.val = 0 then 2 * (armFoldChargeMass M x 0 + armFoldChargeMass M x 1)
       else 2 * (armFoldChargeMass M x 2 + armFoldChargeMass M x 3)) := by
  fin_cases q <;> norm_num [armFoldChargeLine, armHigherFoldUnitWeight,
    Fin.sum_univ_succ] <;> ring

private theorem foldChargeLine_mixed (M : TranslatedArmMode) (x : ℚ) (q : Fin 5) :
    armFoldChargeLine M x (armHigherFoldMixedWeight q) =
      3 * (1 + armModeRankSuffix M + armModeRankMove M 1) -
        (3 / 2) * ((armFoldChargeInterval M x).2 - (armFoldChargeInterval M x).1) +
      (match q.val with
       | 0 => 2 * armFoldChargeMass M x 0 + 2 * armFoldChargeMass M x 1 + armFoldChargeMass M x 3
       | 1 => 2 * armFoldChargeMass M x 0 + 2 * armFoldChargeMass M x 1 + armFoldChargeMass M x 2
       | 2 => armFoldChargeMass M x 1 + 2 * armFoldChargeMass M x 2 + 2 * armFoldChargeMass M x 3
       | 3 => armFoldChargeMass M x 0 + 2 * armFoldChargeMass M x 2 + 2 * armFoldChargeMass M x 3
       | _ => armFoldChargeMass M x 0 + armFoldChargeMass M x 1 + armFoldChargeMass M x 2 + armFoldChargeMass M x 3) := by
  fin_cases q <;> norm_num [armFoldChargeLine, armHigherFoldMixedWeight,
    Fin.sum_univ_succ] <;> ring

private theorem foldChargeMass_coordinates (M : TranslatedArmMode) (x : ℚ) :
    let E := armFoldChargeInterval M x
    let b := (⌊(1 + armModeRankMove M 1) / x⌋ : ℚ) * x
    armFoldChargeMass M x 0 = max 0 (min E.2 (b + x / 2) - max E.1 b) ∧
    armFoldChargeMass M x 1 = max 0 (min E.2 (b + x) - max E.1 (b + x / 2)) ∧
    armFoldChargeMass M x 2 = max 0 (min E.2 (b + 3 * x / 2) - max E.1 (b + x)) ∧
    armFoldChargeMass M x 3 = max 0 (min E.2 (b + 2 * x) - max E.1 (b + 3 * x / 2)) := by
  norm_num [armFoldChargeMass]
  congr 3 <;> ring

private theorem foldChargeMass_sum (M : TranslatedArmMode) {x : ℚ} (hx : 0 < x) :
    (∑ i : Fin 4, armFoldChargeMass M x i) =
      (armFoldChargeInterval M x).2 - (armFoldChargeInterval M x).1 := by
  let E := armFoldChargeInterval M x
  let c := 1 + armModeRankMove M 1
  let b := (⌊c / x⌋ : ℚ) * x
  obtain ⟨hc, hw, hc'⟩ := foldChargeInterval_bounds M hx
  have hb : b ≤ c := (le_div_iff₀ hx).mp (Int.floor_le (c / x))
  have hb' : c < b + x := by
    have h := (div_lt_iff₀ hx).mp (Int.lt_floor_add_one (c / x))
    dsimp only [b]
    linarith only [h]
  have hleft : b ≤ E.1 := hb.trans hc
  have hright : E.2 ≤ b + 2 * x := by dsimp only [E, c] at *; linarith only [hc', hb']
  obtain ⟨h₀, h₁, h₂, h₃⟩ := foldChargeMass_coordinates M x
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  change armFoldChargeMass M x 0 + (armFoldChargeMass M x 1 +
    (armFoldChargeMass M x 2 + armFoldChargeMass M x 3)) = _
  rw [h₀, h₁, h₂, h₃]
  rw [foldChargeOverlap_cumulative _ _ _ _ (by linarith only [hx]),
    foldChargeOverlap_cumulative _ _ _ _ (by linarith only [hx]),
    foldChargeOverlap_cumulative _ _ _ _ (by linarith only [hx]),
    foldChargeOverlap_cumulative _ _ _ _ (by linarith only [hx])]
  have hz : max 0 (min E.2 b - E.1) = 0 :=
    max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hleft))
  have he : max 0 (min E.2 (b + 2 * x) - E.1) = E.2 - E.1 := by
    rw [min_eq_left hright, max_eq_right (sub_nonneg.mpr hw)]
  change _ = E.2 - E.1
  dsimp only [b, c, E] at hz he
  rw [hz, he]
  ring

private theorem foldCharge_formula (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) :
    -armHigherFold D M u x =
      3 * (1 + armModeRankSuffix M + armModeRankMove M 1) -
        (3 / 2) * ((armFoldChargeInterval M x).2 - (armFoldChargeInterval M x).1) +
      (if D.shifts.contains (1 / 2) then
        min (2 * (armFoldChargeMass M x 0 + armFoldChargeMass M x 1) +
          min (armFoldChargeMass M x 2) (armFoldChargeMass M x 3))
        (min (2 * (armFoldChargeMass M x 2 + armFoldChargeMass M x 3) +
          min (armFoldChargeMass M x 0) (armFoldChargeMass M x 1))
          (armFoldChargeMass M x 0 + armFoldChargeMass M x 1 +
            armFoldChargeMass M x 2 + armFoldChargeMass M x 3))
       else min (2 * (armFoldChargeMass M x 0 + armFoldChargeMass M x 1))
         (2 * (armFoldChargeMass M x 2 + armFoldChargeMass M x 3))) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := foldChargeMass_coordinates M x
  by_cases he : ⌊2 * armModeRankSuffix M / x⌋ % 2 = 0 <;>
    simp only [armHigherFold, armFoldChargeInterval, he, ite_true, ite_false,
      Prod.fst, Prod.snd, neg_neg, Rat.cast_id] at * <;>
    rw [← h₀, ← h₁, ← h₂, ← h₃]

private theorem foldCharge_minTranslate (a b c : ℚ) :
    min (a + b) (a + c) = a + min b c := by
  rcases le_total b c with h | h
  · have hh : a + b ≤ a + c := by linarith only [h]
    rw [min_eq_left h, min_eq_left hh]
  · have hh : a + c ≤ a + b := by linarith only [h]
    rw [min_eq_right h, min_eq_right hh]

private theorem foldCharge_unit_min (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hUnit : D.shifts.contains (1 / 2) = false) :
    min (armFoldChargeLine M x (armHigherFoldUnitWeight 0))
      (armFoldChargeLine M x (armHigherFoldUnitWeight 1)) = -armHigherFold D M u x := by
  rw [foldCharge_formula, hUnit]
  simp only [Bool.false_eq_true, ite_false, foldChargeLine_unit]
  norm_num only [Fin.val_zero, Fin.val_one, ite_true, ite_false, zero_ne_one, one_ne_zero]
  exact foldCharge_minTranslate _ _ _

private theorem foldCharge_mixed_min (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hMixed : D.shifts.contains (1 / 2) = true) :
    min (armFoldChargeLine M x (armHigherFoldMixedWeight 0))
      (min (armFoldChargeLine M x (armHigherFoldMixedWeight 1))
        (min (armFoldChargeLine M x (armHigherFoldMixedWeight 2))
          (min (armFoldChargeLine M x (armHigherFoldMixedWeight 3))
            (armFoldChargeLine M x (armHigherFoldMixedWeight 4))))) =
      -armHigherFold D M u x := by
  rw [foldCharge_formula, hMixed]
  simp only [ite_true, foldChargeLine_mixed]
  norm_num
  simp only [foldCharge_minTranslate]
  congr 1
  have h := armHigherFoldMixedForms
    (armFoldChargeMass M x 0 : ℝ) (armFoldChargeMass M x 1 : ℝ)
    (armFoldChargeMass M x 2 : ℝ) (armFoldChargeMass M x 3 : ℝ)
  have hq :
      min (2 * (armFoldChargeMass M x 0 + armFoldChargeMass M x 1) +
          min (armFoldChargeMass M x 2) (armFoldChargeMass M x 3))
        (min (2 * (armFoldChargeMass M x 2 + armFoldChargeMass M x 3) +
          min (armFoldChargeMass M x 0) (armFoldChargeMass M x 1))
          (armFoldChargeMass M x 0 + armFoldChargeMass M x 1 +
            armFoldChargeMass M x 2 + armFoldChargeMass M x 3)) =
      min (2 * armFoldChargeMass M x 0 + 2 * armFoldChargeMass M x 1 + armFoldChargeMass M x 2)
        (min (2 * armFoldChargeMass M x 0 + 2 * armFoldChargeMass M x 1 + armFoldChargeMass M x 3)
          (min (armFoldChargeMass M x 0 + 2 * armFoldChargeMass M x 2 + 2 * armFoldChargeMass M x 3)
            (min (armFoldChargeMass M x 1 + 2 * armFoldChargeMass M x 2 + 2 * armFoldChargeMass M x 3)
              (armFoldChargeMass M x 0 + armFoldChargeMass M x 1 +
                armFoldChargeMass M x 2 + armFoldChargeMass M x 3)))) := by exact_mod_cast h
  rw [hq]
  simp only [min_comm, min_left_comm, min_assoc]

private theorem foldCharge_unit_attains (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hUnit : D.shifts.contains (1 / 2) = false) :
    ∃ q : Fin 2, armFoldChargeLine M x (armHigherFoldUnitWeight q) =
      -armHigherFold D M u x := by
  have h := foldCharge_unit_min D M u x hUnit
  rcases le_total (armFoldChargeLine M x (armHigherFoldUnitWeight 0))
    (armFoldChargeLine M x (armHigherFoldUnitWeight 1)) with hle | hle
  · exact ⟨0, (min_eq_left hle).symm.trans h⟩
  · exact ⟨1, (min_eq_right hle).symm.trans h⟩

private theorem foldCharge_mixed_attains (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hMixed : D.shifts.contains (1 / 2) = true) :
    ∃ q : Fin 5, armFoldChargeLine M x (armHigherFoldMixedWeight q) =
      -armHigherFold D M u x := by
  have h := foldCharge_mixed_min D M u x hMixed
  rcases le_total (armFoldChargeLine M x (armHigherFoldMixedWeight 0))
    (min (armFoldChargeLine M x (armHigherFoldMixedWeight 1))
      (min (armFoldChargeLine M x (armHigherFoldMixedWeight 2))
        (min (armFoldChargeLine M x (armHigherFoldMixedWeight 3))
          (armFoldChargeLine M x (armHigherFoldMixedWeight 4))))) with hle | hle
  · exact ⟨0, (min_eq_left hle).symm.trans h⟩
  rw [min_eq_right hle] at h
  rcases le_total (armFoldChargeLine M x (armHigherFoldMixedWeight 1))
    (min (armFoldChargeLine M x (armHigherFoldMixedWeight 2))
      (min (armFoldChargeLine M x (armHigherFoldMixedWeight 3))
        (armFoldChargeLine M x (armHigherFoldMixedWeight 4)))) with hle | hle
  · exact ⟨1, (min_eq_left hle).symm.trans h⟩
  rw [min_eq_right hle] at h
  rcases le_total (armFoldChargeLine M x (armHigherFoldMixedWeight 2))
    (min (armFoldChargeLine M x (armHigherFoldMixedWeight 3))
      (armFoldChargeLine M x (armHigherFoldMixedWeight 4))) with hle | hle
  · exact ⟨2, (min_eq_left hle).symm.trans h⟩
  rw [min_eq_right hle] at h
  rcases le_total (armFoldChargeLine M x (armHigherFoldMixedWeight 3))
    (armFoldChargeLine M x (armHigherFoldMixedWeight 4)) with hle | hle
  · exact ⟨3, (min_eq_left hle).symm.trans h⟩
  · exact ⟨4, (min_eq_right hle).symm.trans h⟩

private theorem foldChargeMapCost (ts : List ArmHigherResidualType)
    (f : ArmHigherResidualType → ℕ) :
    (ts.zipWith (fun (t : ArmHigherResidualType) (v : ℚ) => armHigherTypeMass t * v)
      (Nat.cast <$> ts.map f)).sum =
      (ts.map (fun t => armHigherTypeMass t * (f t : ℚ))).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_eq_map, List.map_map] at ih
    simpa only [List.map_eq_map, List.map_cons, List.map_map,
      List.zipWith_cons_cons, List.sum_cons] using
      congrArg (fun q : ℚ => armHigherTypeMass t * (f t : ℚ) + q) ih

private theorem foldChargePotentials_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (weight : Fin 4 → ℕ) (anchor : ℕ) :
    let ts := armHigherPivotTypes D M u x (armHigherFoldShape M x)
    let potentials := armFoldChargePotentials D M u x weight anchor
    armHigherPivotCharge D M u x (armHigherFoldShape M x) potentials.1 potentials.2 =
      max 0 (((armHigherOrder D : ℚ) + 1) *
        (1 + armModeRankSuffix M - (ts.1.map armHigherTypeMass).sum) +
        (ts.1.map (fun T => armHigherTypeMass T *
          (armFoldChargePotential M x weight anchor T : ℚ))).sum +
        (ts.2.map (fun T => armHigherTypeMass T *
          (armFoldChargePotential M x weight anchor T : ℚ))).sum) := by
  simp only [armHigherPivotCharge, armFoldChargePotentials, bind_pure_comp]
  rw [foldChargeMapCost, foldChargeMapCost]

private theorem foldChargeFloor_unit (period : ℕ) {x r : ℚ}
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) :
    ⌊((period : ℚ) * x + r) / x⌋ = (period : ℤ) := by
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hx).mpr
    push_cast
    linarith only [hr₀]
  · apply (div_lt_iff₀ hx).mpr
    push_cast
    nlinarith only [hr₁]

private theorem foldChargeFloor_half (period : ℕ) {x r : ℚ}
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) :
    ⌊((period : ℚ) * x + r) / x + 1 / 2⌋ =
      (period : ℤ) + if r < x / 2 then 0 else 1 := by
  by_cases hhalf : r < x / 2
  · simp only [hhalf, ite_true, add_zero]
    apply Int.floor_eq_iff.mpr
    constructor
    · have h := div_nonneg hr₀ hx.le
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]
    · have h : r / x < 1 / 2 := (div_lt_iff₀ hx).mpr (by linarith only [hhalf])
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]
  · simp only [hhalf, ite_false]
    apply Int.floor_eq_iff.mpr
    constructor
    · have h : 1 / 2 ≤ r / x := (le_div_iff₀ hx).mpr (by linarith only [le_of_not_gt hhalf])
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]
    · have h := (div_lt_one hx).mpr hr₁
      have he : ((period : ℚ) * x + r) / x = (period : ℚ) + r / x := by
        field_simp [hx.ne']
        <;> ring
      rw [he]
      push_cast
      linarith only [h]

/-- Only the active order's counts enter this coefficient; lower orders do
not need an irrelevant count hypothesis. -/
private theorem foldChargePrefix_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x r r' : ℚ) (period : ℕ) (first derivative : Bool)
    (hcount : ∀ t ∈ D.collectedTerms,
      t.2.1 = armHigherOrder D - (if first then 1 else 0) →
      ⌊((period : ℚ) * x + r - armModeRankMove M 1 + armModeRankMove M t.1) / x +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den⌋ =
      ⌊((period : ℚ) * x + r' - armModeRankMove M 1 + armModeRankMove M t.1) / x +
        1 - (lownerLambdaPoleIndex t.1 u : ℚ) / t.1.den⌋) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x r' period first derivative := by
  unfold armHigherPrefixDigit
  dsimp only
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨ht, hord⟩ := List.mem_filter.mp ht
  have ho : t.2.1 = armHigherOrder D - (if first then 1 else 0) := by simpa using hord
  rw [hcount t ht ho]

private theorem foldChargePrefix_leading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (derivative : Bool)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x) :
    armHigherPrefixDigit D M u x r period false derivative =
      armHigherPrefixDigit D M u x r' period false derivative := by
  apply foldChargePrefix_congr
  intro t ht hord
  have ho : t.2.1 = 2 := by simpa only [hH, Bool.false_eq_true, ite_false, Nat.sub_zero] using hord
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t ht with h | ⟨_, _, hh⟩
    · exact h
    · omega
  have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
    have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
    norm_num only [Rat.den_one] at hb
    omega
  simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one, sub_add_cancel,
    add_sub_cancel_right]
  exact (foldChargeFloor_unit period hx hr₀ hr₁).trans
    (foldChargeFloor_unit period hx hr'₀ hr'₁).symm

private theorem foldChargePrefix_unit_all (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (first derivative : Bool)
    (hSupport : armHigherStructuredSupport D) (hUnit : (1 / 2 : ℚ) ∉ D.shifts)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x r' period first derivative := by
  apply foldChargePrefix_congr
  intro t ht _
  have hunit : t.1 = 1 := by
    rcases hSupport.2.2 t ht with h | ⟨_, hh, _⟩
    · exact h
    · exfalso
      apply hUnit
      apply List.mem_eraseDups.mpr
      exact List.mem_map.mpr ⟨t, ht, hh⟩
  have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
    have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
    norm_num only [Rat.den_one] at hb
    omega
  simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one, sub_add_cancel,
    add_sub_cancel_right]
  exact (foldChargeFloor_unit period hx hr₀ hr₁).trans
    (foldChargeFloor_unit period hx hr'₀ hr'₁).symm

private theorem foldChargeCount_sameHalf (period : ℕ) {x r r' : ℚ} (g phase : ℚ)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x)
    (hphase : phase = 1 ∨ phase = 1 / 2) (hhalf : r < x / 2 ↔ r' < x / 2) :
    ⌊((period : ℚ) * x + r - g + g) / x + 1 - phase⌋ =
      ⌊((period : ℚ) * x + r' - g + g) / x + 1 - phase⌋ := by
  rcases hphase with h | h
  · simp only [h, sub_add_cancel, add_sub_cancel_right]
    exact (foldChargeFloor_unit period hx hr₀ hr₁).trans
      (foldChargeFloor_unit period hx hr'₀ hr'₁).symm
  · have he (r : ℚ) : ((period : ℚ) * x + r - g + g) / x + 1 - phase =
        ((period : ℚ) * x + r) / x + 1 / 2 := by rw [h]; ring
    rw [he, he, foldChargeFloor_half period hx hr₀ hr₁,
      foldChargeFloor_half period hx hr'₀ hr'₁]
    simp only [hhalf]

private theorem foldChargePrefix_sameHalf (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x r r' : ℚ} (period : ℕ) (first derivative : Bool)
    (hSupport : armHigherStructuredSupport D)
    (hMove : armModeRankMove M (1 / 2) = armModeRankMove M 1)
    (hx : 0 < x) (hr₀ : 0 ≤ r) (hr₁ : r < x) (hr'₀ : 0 ≤ r') (hr'₁ : r' < x)
    (hhalf : r < x / 2 ↔ r' < x / 2) :
    armHigherPrefixDigit D M u x r period first derivative =
      armHigherPrefixDigit D M u x r' period first derivative := by
  apply foldChargePrefix_congr
  intro t ht _
  rcases hSupport.2.2 t ht with hunit | ⟨_, hhalfShift, _⟩
  · have hpole : lownerLambdaPoleIndex (1 : ℚ) u = 1 := by
      have hb := lownerLambdaPoleIndex_bounds (1 : ℚ) u
      norm_num only [Rat.den_one] at hb
      omega
    simp only [hunit, hpole, Rat.den_one, Nat.cast_one, div_one, sub_add_cancel,
      add_sub_cancel_right]
    exact (foldChargeFloor_unit period hx hr₀ hr₁).trans
      (foldChargeFloor_unit period hx hr'₀ hr'₁).symm
  · rw [hhalfShift, hMove]
    apply foldChargeCount_sameHalf period (armModeRankMove M 1)
      ((lownerLambdaPoleIndex (1 / 2) u : ℚ) / (1 / 2 : ℚ).den)
      hx hr₀ hr₁ hr'₀ hr'₁ _ hhalf
    obtain ⟨hp₀, hp₁⟩ := lownerLambdaPoleIndex_bounds (1 / 2 : ℚ) u
    have hden : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [hden] at hp₁ ⊢
    have he : lownerLambdaPoleIndex (1 / 2 : ℚ) u = 1 ∨
        lownerLambdaPoleIndex (1 / 2 : ℚ) u = 2 := by omega
    rcases he with h | h
    · right
      norm_num [h]
    · left
      norm_num [h]

private theorem foldChargeRowParity_flip (j : ℕ) (b : Bool) :
    armHigherRowParity j (!b) = !(armHigherRowParity j b) := by
  have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hcases with h | h <;> cases b <;>
    norm_num [armHigherRowParity, Nat.add_mod, h]

private theorem foldChargePeriods_flip (Q : ArmHigherPivotShape) (b : Bool) :
    armHigherPivotPeriods Q (!b) =
      ((armHigherPivotPeriods Q b).2, (armHigherPivotPeriods Q b).1) := by
  simp only [armHigherPivotPeriods, foldChargeRowParity_flip, Bool.not_not]

private theorem foldChargeEntry_symm (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (first : Bool) (i j : ℕ) :
    armHigherPivotEntry D M u x Q I first i j =
      armHigherPivotEntry D M u x Q I first j i := by
  by_cases hij : i = j
  · subst j
    rfl
  simp only [armHigherPivotEntry, hij, Ne.symm hij, ite_false]
  congr 1
  rw [show (i : ℚ) - j = -((j : ℚ) - i) by ring, div_neg, ← neg_div, neg_sub]

private theorem foldChargeProject_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool)
    (R C : ArmHigherResidualType) (hp : R.parity = C.parity)
    (hj : R.period = C.period) (hb : R.border = C.border)
    (hPrefix : ∀ j first derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) j first derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) j first derivative) :
    armHigherProjectDigits D M u x Q side R = armHigherProjectDigits D M u x Q side C := by
  cases R with | mk I b j border =>
  cases C with | mk J b' j' border' =>
  dsimp only at hp hj hb hPrefix
  subst b'
  subst j'
  subst border'
  simp only [armHigherProjectDigits, armHigherLocalPivot, armHigherBorderDigit,
    armHigherPivotEntry, hPrefix]
  rfl

private theorem foldChargeProject_leading_congr (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool)
    (R C : ArmHigherResidualType) (hp : R.parity = C.parity)
    (hj : R.period = C.period) (hb : R.border = C.border)
    (hPrefix : ∀ j derivative,
      armHigherPrefixDigit D M u x (armHigherCellMid R.cell) j false derivative =
        armHigherPrefixDigit D M u x (armHigherCellMid C.cell) j false derivative) :
    (armHigherProjectDigits D M u x Q side R).leading =
      (armHigherProjectDigits D M u x Q side C).leading := by
  cases R with | mk I b j border =>
  cases C with | mk J b' j' border' =>
  dsimp only at hp hj hb hPrefix
  subst b'
  subst j'
  subst border'
  simp only [armHigherProjectDigits, armHigherLocalPivot, armHigherBorderDigit,
    armHigherPivotEntry, hPrefix]
  rfl

private theorem foldCharge_getD (ts : List ℕ) (i : Fin ts.length) :
    ts.get i = ts.getD i.val 0 := (List.getD_eq_get ts 0 i).symm

/-- One actual A2 residual-role contribution before the outer finite sums. -/
private def foldChargeResidualAt (M : TranslatedArmMode) (x : ℚ) (Q : ArmHigherPivotShape)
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

private theorem foldChargeResidualAt_flip (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) :
    (foldChargeResidualAt M x Q I b j true).map (fun T => {T with parity := !T.parity}) =
      foldChargeResidualAt M x Q I (!b) j false := by
  have hp : armHigherPivotPeriods Q true =
      ((armHigherPivotPeriods Q false).2, (armHigherPivotPeriods Q false).1) :=
    foldChargePeriods_flip Q false
  have hr : armHigherRowParity j true = !(armHigherRowParity j false) :=
    foldChargeRowParity_flip j false
  cases b <;> cases hb : armHigherRowParity j false <;>
    simp only [foldChargeResidualAt, hp, hr, hb, Bool.not_false, Bool.not_true,
      Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, beq_true, beq_false,
      Bool.bne_true, Bool.bne_false, Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true,
      List.map_append]
  all_goals split_ifs <;> rfl

private theorem foldChargeTypes_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) :
    let number := max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
      (Q.principalPeriods + Q.alternatingPeriods)
    let side (isRow : Bool) := (armHigherResidueCells D M u x).flatMap fun I =>
      [false, true].flatMap fun b => (List.range number).flatMap fun j =>
        foldChargeResidualAt M x Q I b j isRow
    armHigherPivotTypes D M u x Q = (side true, side false) := rfl

private theorem foldChargeTypes_side_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ)
    (hflip : ∀ T, f {T with parity := !T.parity} = f T) :
    ((armHigherPivotTypes D M u x Q).1.map f).sum =
      ((armHigherPivotTypes D M u x Q).2.map f).sum := by
  let number := max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
    (Q.principalPeriods + Q.alternatingPeriods)
  have hperiod (I : ArmHigherResidueCell) (b : Bool) (j : ℕ) :
      ((foldChargeResidualAt M x Q I b j true).map f).sum =
        ((foldChargeResidualAt M x Q I (!b) j false).map f).sum := by
    rw [← foldChargeResidualAt_flip, List.map_map]
    simp only [Function.comp_def, hflip]
  have hb (I : ArmHigherResidueCell) (b : Bool) :
      (((List.range number).flatMap fun j => foldChargeResidualAt M x Q I b j true).map f).sum =
        (((List.range number).flatMap fun j => foldChargeResidualAt M x Q I (!b) j false).map f).sum := by
    simp only [List.map_flatMap, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact hperiod I b j
  simp only [List.map_flatMap, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def] at hb
  rw [foldChargeTypes_eq]
  dsimp only
  simp only [List.map_flatMap, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
    List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero]
  rw [hb I false, hb I true]
  simp only [Bool.not_false, Bool.not_true]
  ring

private theorem foldChargePeriods_row_mem (Q : ArmHigherPivotShape) (b : Bool) (j : ℕ) :
    j ∈ (armHigherPivotPeriods Q b).1 ↔
      j < Q.principalPeriods ∨ (Q.principalPeriods ≤ j ∧
        j < Q.principalPeriods + Q.alternatingPeriods ∧ armHigherRowParity j b = true) := by
  simp only [armHigherPivotPeriods, List.mem_append, List.mem_range, List.mem_filter, List.mem_map]
  constructor
  · rintro (h | ⟨⟨k, hk, hkj⟩, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, hp⟩
  · rintro (h | ⟨hlo, hhi, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨j - Q.principalPeriods, by omega, by omega⟩, hp⟩

private theorem foldChargePeriods_mem (Q : ArmHigherPivotShape) (b side : Bool) (j : ℕ) :
    j ∈ (if side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2) ↔
      j < Q.principalPeriods ∨ (Q.principalPeriods ≤ j ∧
        j < Q.principalPeriods + Q.alternatingPeriods ∧ armHigherRowParity j b = side) := by
  cases side
  · simp only [Bool.false_eq_true, ite_false]
    have hf : (armHigherPivotPeriods Q (!b)).1 = (armHigherPivotPeriods Q b).2 :=
      congrArg Prod.fst (foldChargePeriods_flip Q b)
    rw [← hf, foldChargePeriods_row_mem, foldChargeRowParity_flip]
    cases armHigherRowParity j b <;> simp
  · exact foldChargePeriods_row_mem Q b j

private theorem foldChargePeriod_lt (j κ : ℕ) {x residue : ℚ}
    (hx : 0 < x) (hr₀ : 0 ≤ residue) (hr₁ : residue < x) :
    (j : ℚ) * x + residue < (κ : ℚ) * x ↔ j < κ := by
  constructor
  · intro h
    by_contra hj
    have hj' : (κ : ℚ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hj)
    nlinarith only [h, hj', hx, hr₀]
  · intro h
    have hj' : (j : ℚ) + 1 ≤ κ := by exact_mod_cast (show j + 1 ≤ κ by omega)
    nlinarith only [hj', hx, hr₁]

private theorem foldChargeResidualAt_cases (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (b side : Bool) (j : ℕ)
    (T : ArmHigherResidualType) (hT : T ∈ foldChargeResidualAt M x Q I b j side) :
    let w := (j : ℚ) * x + armHigherCellMid I
    let g := armModeRankMove M 1
    let stop := g + 1 + 2 * armModeRankSuffix M
    let phys (s : Bool) := (g ≤ w ∧ w < g + 1) ∨
      (g + 1 ≤ w ∧ w < stop ∧ armHigherRowParity j b = s)
    let own := if side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2
    let opposite := if side then (armHigherPivotPeriods Q b).2 else (armHigherPivotPeriods Q b).1
    (T = ⟨I,b,j,false⟩ ∧ phys side ∧ j ∉ own) ∨
      (T = ⟨I,b,j,true⟩ ∧ j ∈ opposite ∧ ¬phys (!side)) := by
  let w := (j : ℚ) * x + armHigherCellMid I
  let g := armModeRankMove M 1
  let stop := g + 1 + 2 * armModeRankSuffix M
  let own := if side then (armHigherPivotPeriods Q b).1 else (armHigherPivotPeriods Q b).2
  let opposite := if side then (armHigherPivotPeriods Q b).2 else (armHigherPivotPeriods Q b).1
  let common := decide (g ≤ w ∧ w < g + 1)
  let suffix := decide (g + 1 ≤ w ∧ w < stop)
  let parity := armHigherRowParity j b
  let here := common || (suffix && parity == side)
  let there := common || (suffix && parity != side)
  change T ∈ (if here && !(own.contains j) then [⟨I,b,j,false⟩] else []) ++
    (if opposite.contains j && !there then [⟨I,b,j,true⟩] else []) at hT
  dsimp only
  rcases List.mem_append.mp hT with hT | hT
  · by_cases hc : (here && !(own.contains j)) = true
    · rw [if_pos hc] at hT
      have he := List.mem_singleton.mp hT
      refine Or.inl ⟨he, ?_, ?_⟩
      · have hh := (Bool.and_eq_true_iff.mp hc).1
        simpa only [here, common, suffix, parity, g, w, stop, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hh
      · intro hj
        have hh := (Bool.and_eq_true_iff.mp hc).2
        rw [List.contains_iff_mem.mpr hj] at hh
        contradiction
    · simp only [hc, Bool.false_eq_true, ite_false, List.not_mem_nil] at hT
  · by_cases hc : (opposite.contains j && !there) = true
    · rw [if_pos hc] at hT
      have he := List.mem_singleton.mp hT
      refine Or.inr ⟨he, List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).1, ?_⟩
      intro hphys
      have hthere : there = true := by
        have hbne : (parity != side) = (parity == !side) := by
          cases parity <;> cases side <;> rfl
        rw [show there = (common || (suffix && parity != side)) from rfl, hbne]
        simpa only [common, suffix, parity, g, w, stop, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hphys
      have hh := (Bool.and_eq_true_iff.mp hc).2
      rw [hthere] at hh
      contradiction
    · simp only [hc, Bool.false_eq_true, ite_false, List.not_mem_nil] at hT

private theorem foldChargeShape_bounds (M : TranslatedArmMode) {x : ℚ}
    (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1) (hs : 0 ≤ armModeRankSuffix M) :
    let Q := armHigherFoldShape M x
    ((Q.principalPeriods - 1 : ℕ) : ℚ) * x ≤ 1 + armModeRankMove M 1 ∧
      1 + armModeRankMove M 1 < (Q.principalPeriods : ℚ) * x ∧
      (Q.alternatingPeriods : ℚ) * x ≤ 2 * armModeRankSuffix M ∧
      2 * armModeRankSuffix M < ((Q.alternatingPeriods : ℚ) + 2) * x := by
  have hc₀ : 0 ≤ (1 + armModeRankMove M 1) / x := div_nonneg (by linarith only [hg]) hx.le
  have hs₀ : 0 ≤ 2 * armModeRankSuffix M / x := div_nonneg (by linarith only [hs]) hx.le
  have hc₁ := (le_div_iff₀ hx).mp (Nat.floor_le hc₀)
  have hc₂ := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one ((1 + armModeRankMove M 1) / x))
  have hs₁ := (le_div_iff₀ hx).mp (Nat.floor_le hs₀)
  have hs₂ := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (2 * armModeRankSuffix M / x))
  have hk₁ : 2 * (⌊2 * armModeRankSuffix M / x⌋₊ / 2) ≤ ⌊2 * armModeRankSuffix M / x⌋₊ := by omega
  have hk₂ : ⌊2 * armModeRankSuffix M / x⌋₊ + 1 ≤ 2 * (⌊2 * armModeRankSuffix M / x⌋₊ / 2) + 2 := by omega
  have hk₁' : ((2 * (⌊2 * armModeRankSuffix M / x⌋₊ / 2) : ℕ) : ℚ) ≤ ⌊2 * armModeRankSuffix M / x⌋₊ := by exact_mod_cast hk₁
  have hk₂' : (⌊2 * armModeRankSuffix M / x⌋₊ : ℚ) + 1 ≤ ((2 * (⌊2 * armModeRankSuffix M / x⌋₊ / 2) : ℕ) : ℚ) + 2 := by exact_mod_cast hk₂
  push_cast at hk₁' hk₂'
  dsimp only [armHigherFoldShape]
  simp only [show armModeRankMove M 1 + 1 = 1 + armModeRankMove M 1 by ring, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · exact hc₁
  constructor
  · nlinarith only [hc₂]
  constructor
  · nlinarith only [hs₁, hk₁', hx]
  · nlinarith only [hs₂, hk₂', hx]

private def foldChargePeriod (M : TranslatedArmMode) (x : ℚ) (T : ArmHigherResidualType) : ℕ :=
  let Q := armHigherFoldShape M x
  if Q.principalPeriods + Q.alternatingPeriods ≤ T.period then
    T.period - Q.alternatingPeriods else T.period

private def foldChargeNode (x : ℚ) (T : ArmHigherResidualType) : ℚ :=
  (T.period : ℚ) * x + armHigherCellMid T.cell

private def foldChargeFoldNode (M : TranslatedArmMode) (x : ℚ) (T : ArmHigherResidualType) : ℚ :=
  (foldChargePeriod M x T : ℚ) * x + armHigherCellMid T.cell

private def foldChargeIndex (M : TranslatedArmMode) (x : ℚ) (T : ArmHigherResidualType) : Fin 4 :=
  let first := ⌊(1 + armModeRankMove M 1) / x⌋₊
  let half := if armHigherCellMid T.cell < x / 2 then 0 else 1
  ⟨(2 * (foldChargePeriod M x T - first) + half) % 4, Nat.mod_lt _ (by decide)⟩

private theorem foldChargePotential_eq (M : TranslatedArmMode) (x : ℚ)
    (weight : Fin 4 → ℕ) (anchor : ℕ) (T : ArmHigherResidualType) :
    armFoldChargePotential M x weight anchor T =
      if foldChargeNode x T < armModeRankMove M 1 then 3
      else if (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x T ∧
        foldChargeFoldNode M x T < (armFoldChargeInterval M x).2 then
          weight (foldChargeIndex M x T)
      else if foldChargePeriod M x T = anchor then 1 else 2 := rfl

private theorem foldChargeIndex_spec (M : TranslatedArmMode) (x : ℚ) (T : ArmHigherResidualType)
    (hlo : ⌊(1 + armModeRankMove M 1) / x⌋₊ ≤ foldChargePeriod M x T)
    (hhi : foldChargePeriod M x T ≤ ⌊(1 + armModeRankMove M 1) / x⌋₊ + 1) :
    (foldChargeIndex M x T).val / 2 =
      foldChargePeriod M x T - ⌊(1 + armModeRankMove M 1) / x⌋₊ ∧
    (foldChargeIndex M x T).val % 2 = if armHigherCellMid T.cell < x/2 then 0 else 1 := by
  unfold foldChargeIndex
  dsimp only
  split_ifs <;> constructor <;> omega

private theorem foldChargeTypes_member (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ (if side then (armHigherPivotTypes D M u x Q).1 else
      (armHigherPivotTypes D M u x Q).2)) :
    ∃ I ∈ armHigherResidueCells D M u x, ∃ b : Bool, ∃ j : ℕ,
      T ∈ foldChargeResidualAt M x Q I b j side := by
  let number := max (⌊(armModeRankMove M 1 + 1 + 2 * armModeRankSuffix M) / x⌋₊ + 1)
    (Q.principalPeriods + Q.alternatingPeriods)
  have hT' : T ∈ (armHigherResidueCells D M u x).flatMap (fun I =>
      [false,true].flatMap fun b => (List.range number).flatMap fun j =>
        foldChargeResidualAt M x Q I b j side) := by
    cases side <;> simpa only [armHigherPivotTypes, foldChargeResidualAt,
      Bool.false_eq_true, ite_false, ite_true] using hT
  obtain ⟨I,hI,ht⟩ := List.mem_flatMap.mp hT'
  obtain ⟨b,_,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,_,ht⟩ := List.mem_flatMap.mp ht
  exact ⟨I,hI,b,j,ht⟩

private theorem foldChargeFirst_eq (M : TranslatedArmMode) (x : ℚ) :
    (armHigherFoldShape M x).principalPeriods - 1 =
      ⌊(1 + armModeRankMove M 1)/x⌋₊ := by simp [armHigherFoldShape,add_comm]

private theorem foldChargeTail_even (M : TranslatedArmMode) (x : ℚ) :
    (armHigherFoldShape M x).alternatingPeriods % 2 = 0 := by
  simp [armHigherFoldShape,Nat.mul_mod]

private theorem foldChargeInterval_tail_eq (M : TranslatedArmMode) {x : ℚ}
    (hx : 0 < x) (hs : 0 ≤ armModeRankSuffix M) :
    let c := 1 + armModeRankMove M 1
    let Q := armHigherFoldShape M x
    let E := armFoldChargeInterval M x
    c + 2 * armModeRankSuffix M - (Q.alternatingPeriods : ℚ) * x =
      if ⌊2 * armModeRankSuffix M / x⌋ % 2 = 0 then E.2 else E.1 + x := by
  let k := ⌊2 * armModeRankSuffix M / x⌋₊
  have hk : (k : ℤ) = ⌊2 * armModeRankSuffix M / x⌋ :=
    Int.natCast_floor_eq_floor (div_nonneg (by linarith only [hs]) hx.le)
  have hkq : ((⌊2 * armModeRankSuffix M / x⌋ : ℤ) : ℚ) = (k : ℚ) := by
    rw [←hk]
    simp only [Int.cast_natCast]
  have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hsplit : 2 * (k / 2) + k % 2 = k := by omega
  have hsplitq : ((2 * (k / 2) : ℕ) : ℚ) + (k % 2 : ℕ) = (k : ℚ) := by exact_mod_cast hsplit
  have hparity : (⌊2 * armModeRankSuffix M / x⌋ % 2 = 0) ↔ k % 2 = 0 := by
    rw [←hk]
    omega
  rcases hrem with hrem | hrem
  · have he : ⌊2 * armModeRankSuffix M / x⌋ % 2 = 0 := hparity.mpr hrem
    have ht : ((2 * (k / 2) : ℕ) : ℚ) = (k : ℚ) := by simpa only [hrem,Nat.cast_zero,add_zero] using hsplitq
    dsimp only [armHigherFoldShape,armFoldChargeInterval]
    simp only [he,ite_true,Prod.snd,hkq]
    change _ - ((2 * (k / 2) : ℕ) : ℚ)*x = _
    rw [ht]
    ring
  · have he : ¬ ⌊2 * armModeRankSuffix M / x⌋ % 2 = 0 := by rw [hparity]; omega
    have ht : ((2 * (k / 2) : ℕ) : ℚ) + 1 = (k : ℚ) := by simpa only [hrem,Nat.cast_one] using hsplitq
    dsimp only [armHigherFoldShape,armFoldChargeInterval]
    simp only [he,ite_false,Prod.fst,hkq]
    change _ - ((2 * (k / 2) : ℕ) : ℚ)*x = _
    have hprod := congrArg (fun y : ℚ => y*x) ht
    nlinarith only [hprod]

private theorem foldChargeInterval_tail_bounds (M : TranslatedArmMode) {x : ℚ}
    (hx : 0 < x) (hs : 0 ≤ armModeRankSuffix M) :
    let E := armFoldChargeInterval M x
    let stopFold := 1 + armModeRankMove M 1 + 2 * armModeRankSuffix M -
      ((armHigherFoldShape M x).alternatingPeriods : ℚ) * x
    E.2 ≤ stopFold ∧ stopFold ≤ E.1 + x := by
  have he := foldChargeInterval_tail_eq M hx hs
  obtain ⟨hlo,_,hhi⟩ := foldChargeInterval_bounds M hx
  have hw : (armFoldChargeInterval M x).2 ≤ (armFoldChargeInterval M x).1 + x := by
    linarith only [hlo,hhi]
  dsimp only
  rw [he]
  split_ifs <;> constructor <;> first | exact hw | exact le_rfl

private theorem foldChargeInterval_periods (M : TranslatedArmMode) {x : ℚ}
    (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1) :
    let E := armFoldChargeInterval M x
    let first := ⌊(1 + armModeRankMove M 1) / x⌋₊
    (first : ℚ)*x ≤ E.1 ∧ E.2 ≤ ((first : ℚ)+2)*x := by
  have hc₀ : 0 ≤ (1 + armModeRankMove M 1)/x := div_nonneg (by linarith only [hg]) hx.le
  have hb := (le_div_iff₀ hx).mp (Nat.floor_le hc₀)
  have hb' := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one ((1 + armModeRankMove M 1)/x))
  obtain ⟨hlo,_,hhi⟩ := foldChargeInterval_bounds M hx
  constructor
  · exact hb.trans hlo
  · nlinarith only [hhi,hb']

private theorem foldChargeIndex_of_mem (M : TranslatedArmMode) {x : ℚ}
    (T : ArmHigherResidualType) (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1)
    (hr₀ : 0 ≤ armHigherCellMid T.cell) (hr₁ : armHigherCellMid T.cell < x)
    (hE : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x T ∧
      foldChargeFoldNode M x T < (armFoldChargeInterval M x).2) :
    ⌊(1 + armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x T ∧
      foldChargePeriod M x T ≤ ⌊(1 + armModeRankMove M 1)/x⌋₊ + 1 := by
  obtain ⟨hlo,hhi⟩ := foldChargeInterval_periods M hx hg
  have hidx := foldChargePeriod_lt (foldChargePeriod M x T)
  constructor
  · by_contra h
    have ht := (hidx ⌊(1 + armModeRankMove M 1)/x⌋₊ hx hr₀ hr₁).mpr (by omega)
    change foldChargeFoldNode M x T < _ at ht
    linarith only [ht,hlo,hE.1]
  · have ht : foldChargeFoldNode M x T <
        ((⌊(1 + armModeRankMove M 1)/x⌋₊ : ℚ)+2)*x := lt_of_lt_of_le hE.2 hhi
    have he : ((⌊(1 + armModeRankMove M 1)/x⌋₊ + 2 : ℕ) : ℚ) =
        (⌊(1 + armModeRankMove M 1)/x⌋₊ : ℚ)+2 := by push_cast; rfl
    rw [←he] at ht
    have hj := (hidx (⌊(1 + armModeRankMove M 1)/x⌋₊+2) hx hr₀ hr₁).mp ht
    omega

private theorem foldChargeResidualAt_nonprefix (M : TranslatedArmMode) {x : ℚ}
    (I : ArmHigherResidueCell) (b side : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1) (hs : 0 ≤ armModeRankSuffix M)
    (hxhi : x < 2 * armModeRankSuffix M)
    (hr₀ : 0 ≤ armHigherCellMid I) (hr₁ : armHigherCellMid I < x)
    (hT : T ∈ foldChargeResidualAt M x (armHigherFoldShape M x) I b j side)
    (hnode : armModeRankMove M 1 ≤ (j : ℚ) * x + armHigherCellMid I) :
    let Q := armHigherFoldShape M x
    let κ := Q.principalPeriods
    let N := κ + Q.alternatingPeriods
    let w := (j : ℚ) * x + armHigherCellMid I
    let c := 1 + armModeRankMove M 1
    let stop := c + 2 * armModeRankSuffix M
    (T = ⟨I,b,j,false⟩ ∧ N ≤ j ∧ c ≤ w ∧ w < stop ∧ armHigherRowParity j b = side) ∨
      (T = ⟨I,b,j,true⟩ ∧ j = κ - 1 ∧ c ≤ w ∧ w < (κ : ℚ) * x ∧
        armHigherRowParity j b = side) ∨
      (T = ⟨I,b,j,true⟩ ∧ j = N - 1 ∧ stop ≤ w ∧ w < (N : ℚ) * x ∧
        armHigherRowParity j b ≠ side) := by
  let Q := armHigherFoldShape M x
  let κ := Q.principalPeriods
  let N := κ + Q.alternatingPeriods
  let w := (j : ℚ) * x + armHigherCellMid I
  let c := 1 + armModeRankMove M 1
  let stop := c + 2 * armModeRankSuffix M
  have hκ : 1 ≤ κ := by dsimp [κ,Q,armHigherFoldShape]; omega
  have hN : 1 ≤ N := by dsimp only [N]; omega
  have hκcast : ((κ-1 : ℕ) : ℚ) + 1 = κ := by exact_mod_cast (show κ-1+1=κ by omega)
  have hNcast : ((N-1 : ℕ) : ℚ) + 1 = N := by exact_mod_cast (show N-1+1=N by omega)
  have hNsum : (N : ℚ) = (κ : ℚ) + (Q.alternatingPeriods : ℚ) := by dsimp [N]; push_cast; rfl
  obtain ⟨hκlo,hκhi,htlo,_⟩ := foldChargeShape_bounds M hx hg hs
  have hκupper : (κ : ℚ) * x ≤ c + x := by
    change (((κ-1 : ℕ) : ℚ) * x ≤ c) at hκlo
    rw [← hκcast]
    nlinarith only [hκlo]
  have hκstop : (κ : ℚ) * x < stop := by dsimp only [stop]; linarith only [hκupper,hxhi]
  have hNprev : (((N-1 : ℕ) : ℚ) * x) ≤ stop := by
    change (Q.alternatingPeriods : ℚ) * x ≤ 2 * armModeRankSuffix M at htlo
    have he : (((N-1 : ℕ) : ℚ) * x) = (κ : ℚ)*x + (Q.alternatingPeriods : ℚ)*x - x := by
      calc
        _ = ((N : ℚ)-1)*x := by rw [← hNcast]; ring
        _ = _ := by rw [hNsum]; ring
    rw [he]
    dsimp only [stop]
    linarith only [hκupper,htlo]
  have hIndex (a : ℕ) : w < (a : ℚ) * x ↔ j < a := foldChargePeriod_lt j a hx hr₀ hr₁
  obtain (⟨he,hphys,hnot⟩ | ⟨he,hopp,hnot⟩) :=
    foldChargeResidualAt_cases M x Q I b side j T hT
  · have hjκ : κ ≤ j := by
      by_contra h
      exact hnot ((foldChargePeriods_mem Q b side j).mpr (Or.inl (by omega)))
    have hwκ : (κ : ℚ) * x ≤ w := le_of_not_gt (fun h => by have hh := (hIndex κ).mp h; omega)
    have hc : c < w := by
      change c < (κ : ℚ) * x at hκhi
      linarith only [hκhi,hwκ]
    have hsf : c ≤ w ∧ w < stop ∧ armHigherRowParity j b = side := by
      rcases hphys with hcommon | hsuf
      · dsimp only [c,w] at hc
        linarith only [hc,hcommon.2]
      · simpa only [c,w,stop,add_comm (1 : ℚ)] using hsuf
    have hjN : N ≤ j := by
      by_contra h
      apply hnot
      exact (foldChargePeriods_mem Q b side j).mpr (Or.inr ⟨hjκ,by omega,hsf.2.2⟩)
    exact Or.inl ⟨he,hjN,hsf⟩
  · have hopp' : j ∈ (if !side then (armHigherPivotPeriods Q b).1 else
        (armHigherPivotPeriods Q b).2) := by cases side <;> exact hopp
    rcases (foldChargePeriods_mem Q b (!side) j).mp hopp' with hjκ | ⟨hjlo,hjN,hpar⟩
    · change j < κ at hjκ
      have hwκ := (hIndex κ).mpr hjκ
      have hc : c ≤ w := by
        by_contra h
        apply hnot
        exact Or.inl ⟨hnode,by dsimp only [c] at h; linarith only [h]⟩
      have hp : armHigherRowParity j b = side := by
        by_contra hp
        have hp' : armHigherRowParity j b = !side := by cases side <;> cases h : armHigherRowParity j b <;> simp_all
        exact hnot (Or.inr ⟨by dsimp only [c] at hc; linarith only [hc],
          by dsimp only [stop,c,w] at *; linarith only [hwκ,hκstop],hp'⟩)
      have hjprev : κ-1 ≤ j := by
        by_contra h
        have hwprev := (hIndex (κ-1)).mpr (by omega)
        change (((κ-1 : ℕ) : ℚ) * x ≤ c) at hκlo
        linarith only [hwprev,hκlo,hc]
      exact Or.inr (Or.inl ⟨he,by change j = κ-1; omega,hc,hwκ,hp⟩)
    · change κ ≤ j at hjlo
      change j < N at hjN
      have hwN := (hIndex N).mpr hjN
      have hwκ : (κ : ℚ) * x ≤ w := le_of_not_gt (fun h => by have hh := (hIndex κ).mp h; omega)
      have hc : c < w := by change c < (κ : ℚ) * x at hκhi; linarith only [hκhi,hwκ]
      have hstop : stop ≤ w := by
        by_contra h
        apply hnot
        exact Or.inr ⟨by dsimp only [c] at hc; linarith only [hc],by simpa only [stop,c,w,add_comm (1 : ℚ)] using lt_of_not_ge h,hpar⟩
      have hjprev : N-1 ≤ j := by
        by_contra h
        have hwprev := (hIndex (N-1)).mpr (by omega)
        linarith only [hwprev,hNprev,hstop]
      have hp : armHigherRowParity j b ≠ side := by rw [hpar]; cases side <;> decide
      exact Or.inr (Or.inr ⟨he,by change j = N-1; omega,hstop,hwN,hp⟩)

private theorem foldChargeResidual_localPeriod (M : TranslatedArmMode) {x : ℚ}
    (I : ArmHigherResidueCell) (b side : Bool) (j : ℕ) (T : ArmHigherResidualType)
    (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1) (hs : 0 ≤ armModeRankSuffix M)
    (hxhi : x < 2 * armModeRankSuffix M)
    (hr₀ : 0 ≤ armHigherCellMid I) (hr₁ : armHigherCellMid I < x)
    (hT : T ∈ foldChargeResidualAt M x (armHigherFoldShape M x) I b j side)
    (hnode : armModeRankMove M 1 ≤ (j : ℚ) * x + armHigherCellMid I)
    (hLocal : ⌊(1 + armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x T ∧
      foldChargePeriod M x T ≤ ⌊(1 + armModeRankMove M 1)/x⌋₊+1) :
    let Q := armHigherFoldShape M x
    let κ := Q.principalPeriods
    let N := κ + Q.alternatingPeriods
    (T = ⟨I,b,κ-1,true⟩ ∧ foldChargePeriod M x T = κ-1 ∧
      armHigherRowParity (κ-1) b = side) ∨
      (T = ⟨I,b,N,false⟩ ∧ foldChargePeriod M x T = κ ∧
        armHigherRowParity N b = side) := by
  let Q := armHigherFoldShape M x
  let κ := Q.principalPeriods
  let N := κ + Q.alternatingPeriods
  have hκ : 1 ≤ κ := by dsimp [κ,Q,armHigherFoldShape]; omega
  have hNsum : N = κ + Q.alternatingPeriods := rfl
  have hN : 1 ≤ N := by omega
  have hFirst : ⌊(1 + armModeRankMove M 1)/x⌋₊+1 = κ := by
    have h := foldChargeFirst_eq M x
    change κ-1 = ⌊(1 + armModeRankMove M 1)/x⌋₊ at h
    omega
  obtain (⟨he,hjN,_,_,hpar⟩ | ⟨he,hj,_,_,hpar⟩ | ⟨he,hj,hstop,hwN,_⟩) :=
    foldChargeResidualAt_nonprefix M I b side j T hx hg hs hxhi hr₀ hr₁ hT hnode
  · change N ≤ j at hjN
    have hf : foldChargePeriod M x T = j-Q.alternatingPeriods := by
      rw [he]
      change (if N ≤ j then j-Q.alternatingPeriods else j) = _
      rw [if_pos hjN]
    have hj : j = N := by
      have hh := hLocal.2
      rw [hf] at hh
      omega
    exact Or.inr ⟨by simpa only [hj] using he,by change foldChargePeriod M x T = κ; omega,by simpa only [hj] using hpar⟩
  · change j = κ-1 at hj
    have hjN : j < N := by omega
    have hf : foldChargePeriod M x T = j := by
      rw [he]
      change (if N ≤ j then j-Q.alternatingPeriods else j) = _
      rw [if_neg (by omega)]
    exact Or.inl ⟨by simpa only [hj] using he,by change foldChargePeriod M x T = κ-1; omega,by simpa only [hj] using hpar⟩
  · change j = N-1 at hj
    have hjN : j < N := by omega
    have hf : foldChargePeriod M x T = j := by
      rw [he]
      change (if N ≤ j then j-Q.alternatingPeriods else j) = _
      rw [if_neg (by omega)]
    have htail : Q.alternatingPeriods ≤ 1 := by
      have hh := hLocal.2
      rw [hf] at hh
      omega
    have heven : Q.alternatingPeriods % 2 = 0 := foldChargeTail_even M x
    have htail₀ : Q.alternatingPeriods = 0 := by omega
    have hNκ : N = κ := by omega
    have hκcast : ((κ-1 : ℕ) : ℚ)+1 = κ := by exact_mod_cast (show κ-1+1=κ by omega)
    obtain ⟨hκlo,_,_,_⟩ := foldChargeShape_bounds M hx hg hs
    change (((κ-1 : ℕ) : ℚ)*x ≤ 1+armModeRankMove M 1) at hκlo
    have hκstop : (κ : ℚ)*x < 1+armModeRankMove M 1+2*armModeRankSuffix M := by
      rw [←hκcast]
      nlinarith only [hκlo,hxhi]
    change (j : ℚ)*x+armHigherCellMid I < (N : ℚ)*x at hwN
    change 1+armModeRankMove M 1+2*armModeRankSuffix M ≤ (j : ℚ)*x+armHigherCellMid I at hstop
    rw [hNκ] at hwN
    linarith only [hκstop,hwN,hstop]

private theorem foldChargeTypes_cell (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ (if side then (armHigherPivotTypes D M u x Q).1 else
      (armHigherPivotTypes D M u x Q).2)) : T.cell ∈ armHigherResidueCells D M u x := by
  obtain ⟨I,hI,b,j,ht⟩ := foldChargeTypes_member D M u x Q side T hT
  rcases foldChargeResidualAt_cases M x Q I b side j T ht with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> exact hI

private theorem foldChargeTypes_mid (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) (Q : ArmHigherPivotShape) (side : Bool) (T : ArmHigherResidualType)
    (hT : T ∈ (if side then (armHigherPivotTypes D M u x Q).1 else
      (armHigherPivotTypes D M u x Q).2)) :
    0 < armHigherCellMid T.cell ∧ armHigherCellMid T.cell < x := by
  obtain ⟨hlo,hw,hhi⟩ := armHigherResidueCells_bounds D M u hx (foldChargeTypes_cell D M u x Q side T hT)
  unfold armHigherCellMid
  constructor <;> linarith only [hlo,hw,hhi]

private theorem foldChargeType_localPeriod (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (side : Bool) (T : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hT : T ∈ (if side then (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1 else
      (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2))
    (hnode : armModeRankMove M 1 ≤ foldChargeNode x T)
    (hLocal : ⌊(1 + armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x T ∧
      foldChargePeriod M x T ≤ ⌊(1 + armModeRankMove M 1)/x⌋₊+1) :
    let Q := armHigherFoldShape M x
    let κ := Q.principalPeriods
    let N := κ + Q.alternatingPeriods
    (T.border = true ∧ T.period = κ-1 ∧ foldChargePeriod M x T = κ-1 ∧
      armHigherRowParity T.period T.parity = side) ∨
      (T.border = false ∧ T.period = N ∧ foldChargePeriod M x T = κ ∧
        armHigherRowParity T.period T.parity = side) := by
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hx : 0 < x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have hxhi : x < 2*armModeRankSuffix M := hFold.2.2.2.1
  obtain ⟨I,hI,b,j,ht⟩ := foldChargeTypes_member D M u x (armHigherFoldShape M x) side T hT
  have hmeta : T.cell = I ∧ T.period = j ∧ T.parity = b := by
    rcases foldChargeResidualAt_cases M x (armHigherFoldShape M x) I b side j T ht with
      ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hr₀,hr₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) side T hT
  rw [hmeta.1] at hr₀ hr₁
  have hn : armModeRankMove M 1 ≤ (j : ℚ)*x+armHigherCellMid I := by
    simpa only [foldChargeNode,hmeta.1,hmeta.2.1] using hnode
  rcases foldChargeResidual_localPeriod M I b side j T hx hg hs hxhi hr₀.le hr₁ ht hn hLocal with
    ⟨rfl,hp,hpar⟩ | ⟨rfl,hp,hpar⟩
  · exact Or.inl ⟨rfl,rfl,hp,hpar⟩
  · exact Or.inr ⟨rfl,rfl,hp,hpar⟩

private theorem foldChargeType_pair_role (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (R C : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hR : R ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1)
    (hC : C ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2)
    (hRn : armModeRankMove M 1 ≤ foldChargeNode x R)
    (hCn : armModeRankMove M 1 ≤ foldChargeNode x C)
    (hRl : ⌊(1 + armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x R ∧
      foldChargePeriod M x R ≤ ⌊(1 + armModeRankMove M 1)/x⌋₊+1)
    (hCl : ⌊(1 + armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x C ∧
      foldChargePeriod M x C ≤ ⌊(1 + armModeRankMove M 1)/x⌋₊+1)
    (hp : foldChargePeriod M x R = foldChargePeriod M x C) :
    R.period = C.period ∧ R.border = C.border ∧ R.parity ≠ C.parity := by
  have hκ : 1 ≤ (armHigherFoldShape M x).principalPeriods := by
    simp only [armHigherFoldShape]
    omega
  have hr := foldChargeType_localPeriod D M u true R hFold hR hRn hRl
  have hc := foldChargeType_localPeriod D M u false C hFold hC hCn hCl
  rcases hr with ⟨hrb,hrp,hrf,hrpar⟩ | ⟨hrb,hrp,hrf,hrpar⟩ <;>
    rcases hc with ⟨hcb,hcp,hcf,hcpar⟩ | ⟨hcb,hcp,hcf,hcpar⟩
  all_goals first
  | (exfalso; omega)
  | (have hper : R.period = C.period := by omega
     refine ⟨hper,hrb.trans hcb.symm,?_⟩
     intro hpar
     have hh : armHigherRowParity C.period C.parity = true := by simpa only [hper,hpar] using hrpar
     rw [hcpar] at hh
     contradiction)

private theorem foldChargeAnchor_bounds (M : TranslatedArmMode) (x : ℚ) (preferred : ℕ)
    (hp : preferred ≤ 1) :
    ⌊(1 + armModeRankMove M 1)/x⌋₊ ≤ armFoldChargeAnchor M x preferred ∧
      armFoldChargeAnchor M x preferred ≤ ⌊(1 + armModeRankMove M 1)/x⌋₊+1 := by
  unfold armFoldChargeAnchor
  dsimp only
  split_ifs <;> constructor <;> omega

private theorem foldChargeType_nonprefix (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (side : Bool) (T : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hT : T ∈ (if side then (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1 else
      (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2))
    (hnode : armModeRankMove M 1 ≤ foldChargeNode x T) :
    let Q := armHigherFoldShape M x
    let κ := Q.principalPeriods
    let N := κ+Q.alternatingPeriods
    let c := 1+armModeRankMove M 1
    let stop := c+2*armModeRankSuffix M
    (T.border = false ∧ N ≤ T.period ∧ c ≤ foldChargeNode x T ∧
      foldChargeNode x T < stop ∧ armHigherRowParity T.period T.parity = side) ∨
      (T.border = true ∧ T.period = κ-1 ∧ c ≤ foldChargeNode x T ∧
        foldChargeNode x T < (κ : ℚ)*x ∧ armHigherRowParity T.period T.parity = side) ∨
      (T.border = true ∧ T.period = N-1 ∧ stop ≤ foldChargeNode x T ∧
        foldChargeNode x T < (N : ℚ)*x ∧ armHigherRowParity T.period T.parity ≠ side) := by
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hx : 0 < x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have hxhi : x < 2*armModeRankSuffix M := hFold.2.2.2.1
  obtain ⟨I,hI,b,j,ht⟩ := foldChargeTypes_member D M u x (armHigherFoldShape M x) side T hT
  have hmeta : T.cell = I ∧ T.period = j := by
    rcases foldChargeResidualAt_cases M x (armHigherFoldShape M x) I b side j T ht with
      ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> exact ⟨rfl,rfl⟩
  obtain ⟨hr₀,hr₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) side T hT
  rw [hmeta.1] at hr₀ hr₁
  have hn : armModeRankMove M 1 ≤ (j : ℚ)*x+armHigherCellMid I := by
    simpa only [foldChargeNode,hmeta.1,hmeta.2] using hnode
  rcases foldChargeResidualAt_nonprefix M I b side j T hx hg hs hxhi hr₀.le hr₁ ht hn with
    ⟨rfl,hj,hc,hw,hp⟩ | ⟨rfl,hj,hc,hw,hp⟩ | ⟨rfl,hj,hc,hw,hp⟩
  · exact Or.inl ⟨rfl,hj,hc,hw,hp⟩
  · exact Or.inr (Or.inl ⟨rfl,hj,hc,hw,hp⟩)
  · exact Or.inr (Or.inr ⟨rfl,hj,hc,hw,hp⟩)

private theorem foldChargePhysical_period (M : TranslatedArmMode) (x : ℚ) (T : ArmHigherResidualType)
    (hT : (armHigherFoldShape M x).principalPeriods +
      (armHigherFoldShape M x).alternatingPeriods ≤ T.period) :
    foldChargePeriod M x T = T.period-(armHigherFoldShape M x).alternatingPeriods ∧
      (armHigherFoldShape M x).principalPeriods ≤ foldChargePeriod M x T := by
  unfold foldChargePeriod
  dsimp only
  rw [if_pos hT]
  constructor
  · rfl
  · omega

private theorem foldChargePhysical_node (M : TranslatedArmMode) (x : ℚ) (T : ArmHigherResidualType)
    (hT : (armHigherFoldShape M x).principalPeriods +
      (armHigherFoldShape M x).alternatingPeriods ≤ T.period) :
    foldChargeFoldNode M x T = foldChargeNode x T -
      ((armHigherFoldShape M x).alternatingPeriods : ℚ)*x := by
  have hsub : (armHigherFoldShape M x).alternatingPeriods ≤ T.period := by omega
  simp only [foldChargeFoldNode,foldChargeNode,(foldChargePhysical_period M x T hT).1,
    Nat.cast_sub hsub]
  ring

private theorem foldChargeType_inE (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (side : Bool) (T : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hT : T ∈ (if side then (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1 else
      (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2))
    (hnode : armModeRankMove M 1 ≤ foldChargeNode x T)
    (hE : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x T ∧
      foldChargeFoldNode M x T < (armFoldChargeInterval M x).2) :
    let Q := armHigherFoldShape M x
    let κ := Q.principalPeriods
    let N := κ+Q.alternatingPeriods
    (T.border = true ∧ T.period = κ-1 ∧ foldChargePeriod M x T = κ-1 ∧
      armHigherRowParity T.period T.parity = side) ∨
      (T.border = false ∧ T.period = N ∧ foldChargePeriod M x T = κ ∧
        armHigherRowParity T.period T.parity = side) := by
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hx : 0 < x := hFold.1.2.2.1
  obtain ⟨hr₀,hr₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) side T hT
  exact foldChargeType_localPeriod D M u side T hFold hT hnode
    (foldChargeIndex_of_mem M T hx (armModeRankMove_nonneg M hM 1) hr₀.le hr₁ hE)

private theorem foldChargeType_E_no_common (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (side : Bool) (R C : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hR : R ∈ (if side then (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1 else
      (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2))
    (hC : C ∈ (if !side then (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1 else
      (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2))
    (hRn : armModeRankMove M 1 ≤ foldChargeNode x R)
    (hCn : armModeRankMove M 1 ≤ foldChargeNode x C)
    (hE : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x R ∧
      foldChargeFoldNode M x R < (armFoldChargeInterval M x).2) :
    ¬ (R.cell = C.cell ∧ R.parity = C.parity) := by
  intro ⟨hcell,hpar⟩
  let Q := armHigherFoldShape M x
  let κ := Q.principalPeriods
  let τ := Q.alternatingPeriods
  let N := κ+τ
  let c := 1+armModeRankMove M 1
  let stop := c+2*armModeRankSuffix M
  let r := armHigherCellMid C.cell
  have hx : 0 < x := hFold.1.2.2.1
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hs : 0 ≤ armModeRankSuffix M := (armModeRankSuffix_pos M hM).le
  have hκ : 1 ≤ κ := by dsimp [κ,Q,armHigherFoldShape]; omega
  have hNsum : N = κ+τ := rfl
  have hN : 1 ≤ N := by omega
  have hκcast : ((κ-1 : ℕ) : ℚ)+1 = κ := by exact_mod_cast (show κ-1+1=κ by omega)
  have hκprod : (((κ-1 : ℕ) : ℚ)*x)+x = (κ : ℚ)*x := by rw [←hκcast]; ring
  have hPrev : N-1 = κ-1+τ := by omega
  have hPrevQ : ((N-1 : ℕ) : ℚ) = ((κ-1 : ℕ) : ℚ)+(τ : ℚ) := by exact_mod_cast hPrev
  obtain ⟨hElo,_,hEhi⟩ := foldChargeInterval_bounds M hx
  have htail := foldChargeInterval_tail_bounds M hx hs
  change (armFoldChargeInterval M x).2 ≤ stop-(τ : ℚ)*x ∧
    stop-(τ : ℚ)*x ≤ (armFoldChargeInterval M x).1+x at htail
  have hE' : (armFoldChargeInterval M x).1 ≤ (foldChargePeriod M x R : ℚ)*x+r ∧
      (foldChargePeriod M x R : ℚ)*x+r < (armFoldChargeInterval M x).2 := by
    simpa only [foldChargeFoldNode,hcell] using hE
  rcases foldChargeType_inE D M u side R hFold hR hRn hE with
    ⟨_,hRp,hRf,hRpar⟩ | ⟨_,hRp,hRf,hRpar⟩
  · change R.period = κ-1 at hRp
    change foldChargePeriod M x R = κ-1 at hRf
    rw [hRf] at hE'
    have hRP : armHigherRowParity (κ-1) C.parity = side := by
      simpa only [hRp,hpar] using hRpar
    rcases foldChargeType_nonprefix D M u (!side) C hFold hC hCn with
      ⟨_,hCp,_,hCstop,_⟩ | ⟨_,hCp,_,_,hCpar⟩ | ⟨_,hCp,hCstop,_,_⟩
    · change N ≤ C.period at hCp
      change foldChargeNode x C < stop at hCstop
      have hCf : foldChargeFoldNode M x C < stop-(τ : ℚ)*x := by
        rw [foldChargePhysical_node M x C hCp]
        exact sub_lt_sub_right hCstop _
      have hfp : (κ : ℚ) ≤ (foldChargePeriod M x C : ℚ) := by
        exact_mod_cast (foldChargePhysical_period M x C hCp).2
      have hprod := mul_le_mul_of_nonneg_right hfp hx.le
      have hlower : (((κ-1 : ℕ) : ℚ)*x)+r+x ≤ foldChargeFoldNode M x C := by
        change _ ≤ (foldChargePeriod M x C : ℚ)*x+r
        linarith only [hprod,hκprod]
      linarith only [hlower,hE'.1,htail.2,hCf]
    · change C.period = κ-1 at hCp
      have hh : armHigherRowParity (κ-1) C.parity = !side := by simpa only [hCp] using hCpar
      have hh' : side = !side := hRP.symm.trans hh
      cases side <;> simp at hh'
    · change C.period = N-1 at hCp
      change stop ≤ foldChargeNode x C at hCstop
      have hnode : foldChargeNode x C = (((κ-1 : ℕ) : ℚ)*x)+r+(τ : ℚ)*x := by
        unfold foldChargeNode
        rw [hCp,hPrevQ]
        dsimp only [r]
        ring
      linarith only [hnode,hCstop,htail.1,hE'.2]
  · change R.period = N at hRp
    change foldChargePeriod M x R = κ at hRf
    rw [hRf] at hE'
    have hRP : armHigherRowParity N C.parity = side := by simpa only [hRp,hpar] using hRpar
    rcases foldChargeType_nonprefix D M u (!side) C hFold hC hCn with
      ⟨_,hCp,_,hCstop,hCpar⟩ | ⟨_,hCp,hCstart,_,_⟩ | ⟨_,hCp,_,_,hCpar⟩
    · change N ≤ C.period at hCp
      change foldChargeNode x C < stop at hCstop
      have hne : C.period ≠ N := by
        intro he
        have hh : armHigherRowParity N C.parity = !side := by simpa only [he] using hCpar
        have hh' : side = !side := hRP.symm.trans hh
        cases side <;> simp at hh'
      have hj : N+1 ≤ C.period := by omega
      have hf := (foldChargePhysical_period M x C hCp).1
      change foldChargePeriod M x C = C.period-τ at hf
      have hfp : (κ : ℚ)+1 ≤ (foldChargePeriod M x C : ℚ) := by
        have hh : κ+1 ≤ foldChargePeriod M x C := by omega
        exact_mod_cast hh
      have hprod := mul_le_mul_of_nonneg_right hfp hx.le
      have hlower : (κ : ℚ)*x+r+x ≤ foldChargeFoldNode M x C := by
        change _ ≤ (foldChargePeriod M x C : ℚ)*x+r
        nlinarith only [hprod]
      have hCf : foldChargeFoldNode M x C < stop-(τ : ℚ)*x := by
        rw [foldChargePhysical_node M x C hCp]
        exact sub_lt_sub_right hCstop _
      linarith only [hlower,hE'.1,htail.2,hCf]
    · change C.period = κ-1 at hCp
      change c ≤ foldChargeNode x C at hCstart
      have hnode : foldChargeNode x C = (((κ-1 : ℕ) : ℚ)*x)+r := by
        unfold foldChargeNode
        rw [hCp]
      change (armFoldChargeInterval M x).2 ≤ c+x at hEhi
      linarith only [hnode,hCstart,hκprod,hE'.2,hEhi]
    · change C.period = N-1 at hCp
      have hnot : armHigherRowParity (N-1) C.parity ≠ !side := by simpa only [hCp] using hCpar
      have hnext : armHigherRowParity N C.parity = !(armHigherRowParity (N-1) C.parity) := by
        have hh := foldRowParity_odd (N-1) 0 C.parity
        simpa only [Nat.mul_zero,Nat.add_zero,show N-1+1=N by omega] using hh
      rw [hnext] at hRP
      cases side <;> cases hb : armHigherRowParity (N-1) C.parity <;> simp_all

private theorem foldChargeAnchor_other (M : TranslatedArmMode) {x : ℚ}
    (T : ArmHigherResidualType) (preferred : ℕ) (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1)
    (hr₀ : 0 ≤ armHigherCellMid T.cell) (hr₁ : armHigherCellMid T.cell < x)
    (hE : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x T ∧
      foldChargeFoldNode M x T < (armFoldChargeInterval M x).2)
    (hne : foldChargePeriod M x T ≠ armFoldChargeAnchor M x preferred) :
    (foldChargeIndex M x T).val / 2 ≠ preferred := by
  let first := ⌊(1+armModeRankMove M 1)/x⌋₊
  have hloc := foldChargeIndex_of_mem M T hx hg hr₀ hr₁ hE
  change first ≤ foldChargePeriod M x T ∧ foldChargePeriod M x T ≤ first+1 at hloc
  have hspec := (foldChargeIndex_spec M x T hloc.1 hloc.2).1
  change (foldChargeIndex M x T).val/2 = foldChargePeriod M x T-first at hspec
  unfold armFoldChargeAnchor at hne
  dsimp only at hne
  split_ifs at hne with hleft hright
  · have hp : foldChargePeriod M x T = first+1 := by change foldChargePeriod M x T ≠ first at hne; omega
    have hn : ((first+1 : ℕ) : ℚ)*x ≤ foldChargeFoldNode M x T := by
      unfold foldChargeFoldNode
      rw [hp]
      exact le_add_of_nonneg_right hr₀
    change (armFoldChargeInterval M x).2 ≤ ((first+1 : ℕ) : ℚ)*x at hleft
    exfalso
    linarith only [hn,hleft,hE.2]
  · have hp : foldChargePeriod M x T = first := by change foldChargePeriod M x T ≠ first+1 at hne; omega
    have hn : foldChargeFoldNode M x T < ((first+1 : ℕ) : ℚ)*x := by
      apply (foldChargePeriod_lt (foldChargePeriod M x T) (first+1) hx hr₀ hr₁).mpr
      omega
    change ((first+1 : ℕ) : ℚ)*x ≤ (armFoldChargeInterval M x).1 at hright
    exfalso
    linarith only [hn,hright,hE.1]
  · intro hh
    change foldChargePeriod M x T ≠ first+preferred at hne
    omega

private theorem foldChargeWeight_E_pair (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (R C : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (hR : R ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1)
    (hC : C ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2)
    (hRn : armModeRankMove M 1 ≤ foldChargeNode x R)
    (hCn : armModeRankMove M 1 ≤ foldChargeNode x C)
    (hER : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x R ∧
      foldChargeFoldNode M x R < (armFoldChargeInterval M x).2)
    (hEC : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x C ∧
      foldChargeFoldNode M x C < (armFoldChargeInterval M x).2) :
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤
      armHigherFoldCellCharge (D.shifts.contains (1/2))
        (foldChargeIndex M x R) (foldChargeIndex M x C) := by
  classical
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hx : 0 < x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  obtain ⟨hr₀,hr₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) true R hR
  obtain ⟨hc₀,hc₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) false C hC
  have hrl := foldChargeIndex_of_mem M R hx hg hr₀.le hr₁ hER
  have hcl := foldChargeIndex_of_mem M C hx hg hc₀.le hc₁ hEC
  have hrs := foldChargeIndex_spec M x R hrl.1 hrl.2
  have hcs := foldChargeIndex_spec M x C hcl.1 hcl.2
  have hoff := foldChargeType_E_no_common D M u true R C hFold hR hC hRn hCn hER
  have hw := armHigherFold_weight D M u x hFold hAdmit R C
    (foldChargeTypes_cell D M u x (armHigherFoldShape M x) true R hR)
    (foldChargeTypes_cell D M u x (armHigherFoldShape M x) false C hC)
  rw [if_neg hoff] at hw
  unfold armHigherFoldCellCharge
  by_cases hi : (foldChargeIndex M x R).val/2 = (foldChargeIndex M x C).val/2
  · rw [if_pos hi]
    have hp : foldChargePeriod M x R = foldChargePeriod M x C := by
      rw [hrs.1,hcs.1] at hi
      omega
    obtain ⟨hj,hb,hpar⟩ := foldChargeType_pair_role D M u R C hFold hR hC hRn hCn hrl hcl hp
    rw [if_pos ⟨hj,hb,hpar⟩] at hw
    by_cases hm : D.shifts.contains (1/2) = true
    · rw [if_pos hm] at hw
      by_cases heq : foldChargeIndex M x R = foldChargeIndex M x C
      · rw [if_neg (fun h => h.2 heq)]
        have hhalf : armHigherCellMid R.cell < x/2 ↔ armHigherCellMid C.cell < x/2 := by
          have hh := congrArg (fun i : Fin 4 => i.val%2) heq
          rw [hrs.2,hcs.2] at hh
          by_cases hr : armHigherCellMid R.cell < x/2 <;>
            by_cases hc : armHigherCellMid C.cell < x/2
          all_goals
            simp only [hr,hc,ite_true,ite_false] at hh
            first
            | exact ⟨fun _ => hc,fun _ => hr⟩
            | exact ⟨fun hh => (hr hh).elim,fun hh => (hc hh).elim⟩
            | (exfalso; omega)
        rw [if_pos hhalf] at hw
        exact hw
      · rw [if_pos ⟨hm,heq⟩]
        split_ifs at hw <;> omega
    · rw [if_neg hm] at hw
      rw [if_neg (fun h => hm h.1)]
      exact hw
  · rw [if_neg hi]
    split_ifs at hw <;> omega

private theorem foldChargeWeight_le_three (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) : armHigherPivotWeight D M u x Q R C ≤ 3 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH]
  omega

private theorem foldChargeWeight_off (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity)) :
    armHigherPivotWeight D M u x Q R C ≤ 2 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH, if_neg hOff]
  split_ifs <;> norm_num

private theorem foldChargeWeight_sameLeading (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hL : (armHigherProjectDigits D M u x Q true R).leading =
      (armHigherProjectDigits D M u x Q false C).leading) :
    armHigherPivotWeight D M u x Q R C ≤ 1 := by
  classical
  unfold armHigherPivotWeight
  dsimp only
  rw [hH, if_neg hOff, hL]
  simp only [mul_comm, sub_self, ne_eq, not_true_eq_false, ite_false]
  split_ifs <;> norm_num

private theorem foldChargeWeight_sameDigits (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (R C : ArmHigherResidualType)
    (hH : armHigherOrder D = 2) (hOff : ¬ (R.cell = C.cell ∧ R.parity = C.parity))
    (hL : (armHigherProjectDigits D M u x Q true R).leading =
      (armHigherProjectDigits D M u x Q false C).leading)
    (hF : (armHigherProjectDigits D M u x Q true R).first =
      (armHigherProjectDigits D M u x Q false C).first) :
    armHigherPivotWeight D M u x Q R C = 0 := by
  classical
  have hz :
      (armHigherProjectDigits D M u x Q false C).leading.1 *
        (armHigherProjectDigits D M u x Q false C).first.2 -
        (armHigherProjectDigits D M u x Q false C).leading.2 *
        (armHigherProjectDigits D M u x Q false C).first.1 +
      ((armHigherProjectDigits D M u x Q false C).first.1 *
        (armHigherProjectDigits D M u x Q false C).leading.2 -
        (armHigherProjectDigits D M u x Q false C).first.2 *
        (armHigherProjectDigits D M u x Q false C).leading.1) = 0 := by ring
  unfold armHigherPivotWeight
  dsimp only
  rw [hH, if_neg hOff, hL, hF]
  simp only [mul_comm, sub_self, ne_eq, not_true_eq_false, ite_false, hz]
  norm_num

private theorem foldChargePartition (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x lo hi l r base : ℚ) (hx : 0 < x)
    (hclip : ∀ lo hi : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi hi - max I.lo lo))).sum = max 0 (min x hi - max 0 lo))
    (hl : base ≤ l) (hr : r ≤ base + x) :
    ((armHigherResidueCells D M u x).map (fun I =>
      max 0 (min I.hi (min hi r - base) - max I.lo (max lo l - base)))).sum =
      max 0 (min hi r - max lo l) := by
  rw [hclip]
  have hh : min hi r - base ≤ x := by
    have h := min_le_right hi r
    linarith only [h, hr]
  have hl' : 0 ≤ max lo l - base := by
    have h := le_max_right lo l
    linarith only [h, hl]
  rw [min_eq_right hh, max_eq_right hl']
  congr 1
  ring

private theorem foldChargeMass_partition (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x)
    (hclip : ∀ lo hi : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi hi - max I.lo lo))).sum = max 0 (min x hi - max 0 lo))
    (i : Fin 4) :
    let E := armFoldChargeInterval M x
    let base := (⌊(1 + armModeRankMove M 1) / x⌋ : ℚ) * x
    let period := base + ((i.val / 2 : ℕ) : ℚ) * x
    armFoldChargeMass M x i =
      ((armHigherResidueCells D M u x).map (fun I =>
        max 0 (min I.hi (min E.2 (base + ((i.val : ℚ) + 1) * x / 2) - period) -
          max I.lo (max E.1 (base + (i.val : ℚ) * x / 2) - period)))).sum := by
  dsimp only
  unfold armFoldChargeMass
  dsimp only
  refine (foldChargePartition D M u x _ _ _ _ _ hx hclip ?_ ?_).symm
  · fin_cases i <;> norm_num <;> linarith only [hx]
  · fin_cases i <;> norm_num <;> linarith only [hx]

private theorem foldChargeCenteredCost (ts : List ArmHigherResidualType)
    (f : ArmHigherResidualType → ℕ) :
    (ts.map (fun T => armHigherTypeMass T * ((f T : ℚ)-3/2))).sum =
      (ts.map (fun T => armHigherTypeMass T * (f T : ℚ))).sum -
        (3/2)*(ts.map armHigherTypeMass).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

private theorem foldChargeCentered_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (weight : Fin 4 → ℕ) (anchor : ℕ)
    (hH : armHigherOrder D = 2) :
    let ts := armHigherPivotTypes D M u x (armHigherFoldShape M x)
    let potentials := armFoldChargePotentials D M u x weight anchor
    armHigherPivotCharge D M u x (armHigherFoldShape M x) potentials.1 potentials.2 =
      max 0 (3*(1+armModeRankSuffix M) +
        ((ts.1++ts.2).map (fun T => armHigherTypeMass T *
          ((armFoldChargePotential M x weight anchor T : ℚ)-3/2))).sum) := by
  have hMass := foldChargeTypes_side_sum D M u x (armHigherFoldShape M x)
    armHigherTypeMass (fun T => rfl)
  dsimp only
  rw [foldChargePotentials_value,hH]
  simp only [Nat.cast_ofNat,List.map_append,List.sum_append,foldChargeCenteredCost]
  rw [←hMass]
  congr 1
  ring

private theorem foldChargeCentered_side (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (weight : Fin 4 → ℕ) (anchor : ℕ) :
    let ts := armHigherPivotTypes D M u x (armHigherFoldShape M x)
    let f := fun T => armHigherTypeMass T * ((armFoldChargePotential M x weight anchor T : ℚ)-3/2)
    (ts.1.map f).sum = (ts.2.map f).sum := by
  dsimp only
  exact foldChargeTypes_side_sum D M u x (armHigherFoldShape M x) _ (fun T => rfl)

private theorem foldChargeCell_clip (I : ArmHigherResidueCell) (lo hi : ℚ)
    (hI : I.lo < I.hi) (hlo : lo ≤ I.lo ∨ I.hi ≤ lo) (hhi : hi ≤ I.lo ∨ I.hi ≤ hi) :
    (if lo ≤ armHigherCellMid I ∧ armHigherCellMid I < hi then I.hi-I.lo else 0) =
      max 0 (min I.hi hi - max I.lo lo) := by
  have hm₀ : I.lo < armHigherCellMid I := by unfold armHigherCellMid; linarith only [hI]
  have hm₁ : armHigherCellMid I < I.hi := by unfold armHigherCellMid; linarith only [hI]
  by_cases h : lo ≤ armHigherCellMid I ∧ armHigherCellMid I < hi
  · have hl : lo ≤ I.lo := hlo.resolve_right (by linarith only [h.1,hm₁])
    have hr : I.hi ≤ hi := hhi.resolve_left (by linarith only [h.2,hm₀])
    rw [if_pos h,min_eq_left hr,max_eq_left hl,max_eq_right (by linarith only [hI])]
  · have hn : min I.hi hi - max I.lo lo ≤ 0 := by
      by_contra hn
      have hminmax : max I.lo lo < min I.hi hi := by linarith only [hn]
      have hl : lo < I.hi := lt_of_le_of_lt (le_max_right _ _) (hminmax.trans_le (min_le_left _ _))
      have hr : I.lo < hi := lt_of_le_of_lt (le_max_left _ _) (hminmax.trans_le (min_le_right _ _))
      have hl' := hlo.resolve_right (not_le_of_gt hl)
      have hr' := hhi.resolve_left (not_le_of_gt hr)
      exact h ⟨hl'.trans hm₀.le,hm₁.trans_le hr'⟩
    rw [if_neg h,max_eq_left hn]

private theorem foldChargeTranslated_no_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0 < x) {I : ArmHigherResidueCell}
    (hI : I ∈ armHigherResidueCells D M u x) (a : ℚ)
    (hcut : armHigherResidue x a = 0 ∨ armHigherResidue x a ∈ armHigherResidueCuts D M x)
    (j : ℤ) : a+(j : ℚ)*x ≤ I.lo ∨ I.hi ≤ a+(j : ℚ)*x := by
  obtain ⟨hlo,_,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hres : armHigherResidue x a ≤ I.lo ∨ I.hi ≤ armHigherResidue x a := by
    rcases hcut with hz | hc
    · exact Or.inl (hz.symm ▸ hlo)
    · exact armHigherResidueCells_no_cut D M u hx hI hc
  by_cases hleft : a+(j : ℚ)*x ≤ I.lo
  · exact Or.inl hleft
  · apply Or.inr
    by_contra hright
    have ht₀ : 0 ≤ a+(j : ℚ)*x := by linarith only [hlo,hleft]
    have ht₁ : a+(j : ℚ)*x < x := by linarith only [hhi,hright]
    have he : armHigherResidue x a = a+(j : ℚ)*x :=
      (armHigherResidue_add_intMul hx a j).symm.trans (armHigherResidue_eq_self hx ht₀ ht₁)
    rw [he] at hres
    rcases hres with h | h <;> linarith only [h,hleft,hright]

private theorem foldChargeEndpoint_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x a : ℚ) (ha : a = armModeRankMove M 1 ∨ a = 1+armModeRankMove M 1 ∨
      a = 1+armModeRankMove M 1+2*armModeRankSuffix M) :
    armHigherResidue x a ∈ armHigherResidueCuts D M x := by
  unfold armHigherResidueCuts
  apply List.mem_map.mpr
  refine ⟨a,List.mem_append_left _ ?_,rfl⟩
  rcases ha with rfl | rfl | rfl <;> simp [add_comm]

private theorem foldChargeHalf_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (hHalf : D.shifts.contains (1/2) = true)
    (hMove : armModeRankMove M (1/2) = armModeRankMove M 1) :
    armHigherResidue x (x/2) ∈ armHigherResidueCuts D M x := by
  unfold armHigherResidueCuts
  apply List.mem_map.mpr
  refine ⟨x/2,List.mem_append_right _ ?_,rfl⟩
  simp only [hHalf,ite_true,List.mem_singleton]
  rw [hMove]
  ring

private theorem foldChargeFiniteDiff (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map (fun j => f (j+1)-f j)).sum = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,ih]
    ring

private theorem foldChargeTiles_sum (n : ℕ) {x lo hi : ℚ} (hx : 0 < x)
    (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ (n : ℚ)*x) :
    ((List.range n).map (fun j => max 0
      (min hi (((j+1 : ℕ) : ℚ)*x) - max lo ((j : ℚ)*x)))).sum = hi-lo := by
  let f (j : ℕ) := max 0 (min hi ((j : ℚ)*x)-lo)
  calc
    _ = ((List.range n).map (fun j => f (j+1)-f j)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      apply foldChargeOverlap_cumulative
      push_cast
      linarith only [hx]
    _ = f n-f 0 := foldChargeFiniteDiff f n
    _ = hi-lo := by
      dsimp only [f]
      rw [min_eq_left hhi,max_eq_right (sub_nonneg.mpr hlh)]
      simp only [Nat.cast_zero,zero_mul,min_eq_right (hlo.trans hlh),zero_sub,
        max_eq_left (neg_nonpos.mpr hlo),sub_zero]

set_option maxHeartbeats 1200000 in
private theorem foldChargeLocal_price (x δ small r w₀ w₁ : ℚ) (odd : Bool) (preferred : ℕ)
    (hx : 0 < x) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < x) (hs₀ : 0 ≤ small) (hs₁ : small < x)
    (hr₀ : 0 ≤ r) (hr₁ : r < x) (hp : preferred ≤ 1) :
    let lo := if odd then δ+small else δ
    let hi := if odd then δ+x else δ+small
    let anchor : ℕ := if hi ≤ x then 0 else if x ≤ lo then 1 else preferred
    let φ₀ := if lo ≤ r ∧ r < hi then w₀ else if anchor = 0 then 1 else 2
    let φ₁ := if lo ≤ x+r ∧ x+r < hi then w₁ else if anchor = 1 then 1 else 2
    (if δ ≤ r then φ₀-3/2 else 0) +
      (if odd then 0 else if δ+small ≤ r then 1/2 else 0) +
      (if odd then (if r < δ+small then φ₁-3/2 else 0)
        else (if r < δ+small-x then φ₁-3/2 else 0)) +
      (if odd then (if r < δ+small-x then 1/2 else 0) else 0) =
      (if lo ≤ r ∧ r < hi then w₀-3/2 else 0) +
        (if lo ≤ x+r ∧ x+r < hi then w₁-3/2 else 0) := by
  have hp' : preferred = 0 ∨ preferred = 1 := by omega
  cases odd <;> rcases hp' with rfl | rfl <;>
    simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,ite_and]
  all_goals split_ifs at * <;> simp_all <;> (try ring_nf) <;> linarith

private theorem foldChargeWeight_local_period (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (R C : ArmHigherResidualType)
    (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (hR : R ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1)
    (hC : C ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2)
    (hRn : armModeRankMove M 1 ≤ foldChargeNode x R)
    (hCn : armModeRankMove M 1 ≤ foldChargeNode x C)
    (hRl : ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x R ∧
      foldChargePeriod M x R ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1)
    (hCl : ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x C ∧
      foldChargePeriod M x C ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1)
    (hp : foldChargePeriod M x R = foldChargePeriod M x C) :
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤ 1 := by
  classical
  obtain ⟨hj,hb,hn⟩ := foldChargeType_pair_role D M u R C hFold hR hC hRn hCn hRl hCl hp
  have hoff : ¬ (R.cell=C.cell ∧ R.parity=C.parity) := fun h => hn h.2
  have hw := armHigherFold_weight D M u x hFold hAdmit R C
    (foldChargeTypes_cell D M u x (armHigherFoldShape M x) true R hR)
    (foldChargeTypes_cell D M u x (armHigherFoldShape M x) false C hC)
  rw [if_neg hoff,if_pos ⟨hj,hb,hn⟩] at hw
  split_ifs at hw <;> omega

private theorem foldChargePotential_edge (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (hp : preferred ≤ 1)
    (hCover : ∀ i j : Fin 4, armHigherFoldCellCharge (D.shifts.contains (1/2)) i j ≤ weight i+weight j)
    (hOther : ∀ i : Fin 4, i.val/2 ≠ preferred → 1 ≤ weight i)
    (R C : ArmHigherResidualType)
    (hR : R ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).1)
    (hC : C ∈ (armHigherPivotTypes D M u x (armHigherFoldShape M x)).2) :
    armHigherPivotWeight D M u x (armHigherFoldShape M x) R C ≤
      armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) R +
        armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) C := by
  classical
  let a := armFoldChargeAnchor M x preferred
  have hH : armHigherOrder D = 2 := hFold.2.1
  have hw₃ := foldChargeWeight_le_three D M u x (armHigherFoldShape M x) R C hH
  by_cases hRp : foldChargeNode x R < armModeRankMove M 1
  · rw [foldChargePotential_eq M x weight a R,if_pos hRp]
    omega
  by_cases hCp : foldChargeNode x C < armModeRankMove M 1
  · rw [foldChargePotential_eq M x weight a C,if_pos hCp]
    omega
  have hRn := le_of_not_gt hRp
  have hCn := le_of_not_gt hCp
  have hM : M.Covers D.shifts := hFold.1.2.1
  have hx : 0 < x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  obtain ⟨hr₀,hr₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) true R hR
  obtain ⟨hc₀,hc₁⟩ := foldChargeTypes_mid D M u hx (armHigherFoldShape M x) false C hC
  have hab := foldChargeAnchor_bounds M x preferred hp
  change ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ a ∧ a ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1 at hab
  rw [foldChargePotential_eq M x weight a R,if_neg hRp,
    foldChargePotential_eq M x weight a C,if_neg hCp]
  by_cases hER : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x R ∧
      foldChargeFoldNode M x R < (armFoldChargeInterval M x).2
  · rw [if_pos hER]
    have hrl := foldChargeIndex_of_mem M R hx hg hr₀.le hr₁ hER
    have hoff := foldChargeType_E_no_common D M u true R C hFold hR hC hRn hCn hER
    have hw₂ := foldChargeWeight_off D M u x (armHigherFoldShape M x) R C hH hoff
    by_cases hEC : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x C ∧
        foldChargeFoldNode M x C < (armFoldChargeInterval M x).2
    · rw [if_pos hEC]
      exact (foldChargeWeight_E_pair D M u R C hFold hAdmit hR hC hRn hCn hER hEC).trans (hCover _ _)
    · rw [if_neg hEC]
      by_cases hCa : foldChargePeriod M x C = a
      · rw [if_pos hCa]
        by_cases hper : foldChargePeriod M x R = foldChargePeriod M x C
        · have hcl : ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x C ∧
              foldChargePeriod M x C ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1 := by simpa only [hCa] using hab
          have hw₁ := foldChargeWeight_local_period D M u R C hFold hAdmit hR hC hRn hCn hrl hcl hper
          omega
        · have hne : foldChargePeriod M x R ≠ a := fun hh => hper (hh.trans hCa.symm)
          have hi := foldChargeAnchor_other M R preferred hx hg hr₀.le hr₁ hER hne
          have hh := hOther _ hi
          omega
      · rw [if_neg hCa]
        omega
  · rw [if_neg hER]
    by_cases hEC : (armFoldChargeInterval M x).1 ≤ foldChargeFoldNode M x C ∧
        foldChargeFoldNode M x C < (armFoldChargeInterval M x).2
    · rw [if_pos hEC]
      have hcl := foldChargeIndex_of_mem M C hx hg hc₀.le hc₁ hEC
      have hs := foldChargeType_E_no_common D M u false C R hFold hC hR hCn hRn hEC
      have hoff : ¬ (R.cell=C.cell ∧ R.parity=C.parity) := fun hh => hs ⟨hh.1.symm,hh.2.symm⟩
      have hw₂ := foldChargeWeight_off D M u x (armHigherFoldShape M x) R C hH hoff
      by_cases hRa : foldChargePeriod M x R = a
      · rw [if_pos hRa]
        by_cases hper : foldChargePeriod M x R = foldChargePeriod M x C
        · have hrl : ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x R ∧
              foldChargePeriod M x R ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1 := by simpa only [hRa] using hab
          have hw₁ := foldChargeWeight_local_period D M u R C hFold hAdmit hR hC hRn hCn hrl hcl hper
          omega
        · have hne : foldChargePeriod M x C ≠ a := fun hh => hper (hRa.trans hh.symm)
          have hi := foldChargeAnchor_other M C preferred hx hg hc₀.le hc₁ hEC hne
          have hh := hOther _ hi
          omega
      · rw [if_neg hRa]
        omega
    · rw [if_neg hEC]
      by_cases hRa : foldChargePeriod M x R = a <;> by_cases hCa : foldChargePeriod M x C = a
      · rw [if_pos hRa,if_pos hCa]
        have hrl : ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x R ∧
            foldChargePeriod M x R ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1 := by simpa only [hRa] using hab
        have hcl : ⌊(1+armModeRankMove M 1)/x⌋₊ ≤ foldChargePeriod M x C ∧
            foldChargePeriod M x C ≤ ⌊(1+armModeRankMove M 1)/x⌋₊+1 := by simpa only [hCa] using hab
        obtain ⟨_,_,hn⟩ := foldChargeType_pair_role D M u R C hFold hR hC hRn hCn hrl hcl (hRa.trans hCa.symm)
        exact foldChargeWeight_off D M u x (armHigherFoldShape M x) R C hH (fun hh => hn hh.2)
      · rw [if_pos hRa,if_neg hCa]
        omega
      · rw [if_neg hRa,if_pos hCa]
        omega
      · rw [if_neg hRa,if_neg hCa]
        omega

private theorem foldChargeMap_getD (ts : List ArmHigherResidualType)
    (f : ArmHigherResidualType → ℕ) (i : Fin ts.length) :
    (ts.map f).getD i.val 0 = f (ts.get i) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt)]
  simp only [List.getElem_map,List.get_eq_getElem]

private theorem foldChargePotentials_feasible (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (hp : preferred ≤ 1) (hMax : ∀ i, weight i ≤ 3)
    (hCover : ∀ i j : Fin 4, armHigherFoldCellCharge (D.shifts.contains (1/2)) i j ≤ weight i+weight j)
    (hOther : ∀ i : Fin 4, i.val/2 ≠ preferred → 1 ≤ weight i) :
    let potentials := armFoldChargePotentials D M u x weight (armFoldChargeAnchor M x preferred)
    armHigherFeasible D M u x (armHigherFoldShape M x) potentials.1 potentials.2 := by
  dsimp only [armFoldChargePotentials]
  unfold armHigherFeasible
  dsimp only
  refine ⟨by simp,by simp,?_,?_,?_⟩
  · intro v hv
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hv
    simpa only [hFold.2.1] using foldChargePotential_le M x weight (armFoldChargeAnchor M x preferred) T hMax
  · intro v hv
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hv
    simpa only [hFold.2.1] using foldChargePotential_le M x weight (armFoldChargeAnchor M x preferred) T hMax
  · intro i j
    rw [foldChargeMap_getD _ _ i,foldChargeMap_getD _ _ j]
    exact foldChargePotential_edge D M u weight preferred hFold hAdmit hp hCover hOther _ _
      (List.get_mem _ i) (List.get_mem _ j)

private theorem foldChargeUnit_props (q : Fin 2) :
    1-q.val ≤ 1 ∧ (∀ i : Fin 4, armHigherFoldUnitWeight q i ≤ 3) ∧
      (∀ i : Fin 4, i.val/2 ≠ 1-q.val → 1 ≤ armHigherFoldUnitWeight q i) := by
  fin_cases q <;> decide

private theorem foldChargeMixed_props (q : Fin 5) :
    armHigherFoldMixedAnchor q ≤ 1 ∧ (∀ i : Fin 4, armHigherFoldMixedWeight q i ≤ 3) ∧
      (∀ i : Fin 4, i.val/2 ≠ armHigherFoldMixedAnchor q → 1 ≤ armHigherFoldMixedWeight q i) := by
  fin_cases q <;> decide

private theorem foldChargeUnit_feasible (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (q : Fin 2) (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (hUnit : D.shifts.contains (1/2) = false) :
    let potentials := armFoldChargePotentials D M u x (armHigherFoldUnitWeight q)
      (armFoldChargeAnchor M x (1-q.val))
    armHigherFeasible D M u x (armHigherFoldShape M x) potentials.1 potentials.2 := by
  obtain ⟨hp,hm,ho⟩ := foldChargeUnit_props q
  refine foldChargePotentials_feasible D M u (armHigherFoldUnitWeight q) (1-q.val) hFold hAdmit hp hm ?_ ho
  intro i j
  simpa only [hUnit] using armHigherFoldUnitWeight_cover q i j

private theorem foldChargeMixed_feasible (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (q : Fin 5) (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x))
    (hMixed : D.shifts.contains (1/2) = true) :
    let potentials := armFoldChargePotentials D M u x (armHigherFoldMixedWeight q)
      (armFoldChargeAnchor M x (armHigherFoldMixedAnchor q))
    armHigherFeasible D M u x (armHigherFoldShape M x) potentials.1 potentials.2 := by
  obtain ⟨hp,hm,ho⟩ := foldChargeMixed_props q
  refine foldChargePotentials_feasible D M u (armHigherFoldMixedWeight q) (armHigherFoldMixedAnchor q) hFold hAdmit hp hm ?_ ho
  intro i j
  simpa only [hMixed] using armHigherFoldMixedWeight_cover q i j

/-- Pure multiplicity of the actual row roles in one source period.
This is an A2 list identity, not a native prime-label count. -/
private def foldChargeRowFactor (M : TranslatedArmMode) (x : ℚ) (Q : ArmHigherPivotShape)
    (I : ArmHigherResidueCell) (j : ℕ) : ℕ :=
  let node := (j : ℚ)*x+armHigherCellMid I
  let g := armModeRankMove M 1
  let common := decide (g ≤ node ∧ node < g+1)
  let suffix := decide (g+1 ≤ node ∧ node < g+1+2*armModeRankSuffix M)
  if j < Q.principalPeriods then (if common then 0 else if suffix then 1 else 2)
  else if j < Q.principalPeriods+Q.alternatingPeriods then
    (if common then 1 else if suffix then 0 else 1)
  else (if common then 2 else if suffix then 1 else 0)

private theorem foldChargeResidualAt_row_count (M : TranslatedArmMode) (x : ℚ)
    (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell) (j : ℕ)
    (f : ArmHigherResidualType → ℚ) (v : ℚ)
    (hf : ∀ b border, f ⟨I,b,j,border⟩ = v) :
    let node := (j : ℚ)*x+armHigherCellMid I
    let g := armModeRankMove M 1
    let common := decide (g ≤ node ∧ node < g+1)
    let suffix := decide (g+1 ≤ node ∧ node < g+1+2*armModeRankSuffix M)
    let count : ℕ := if j < Q.principalPeriods then
      (if common then 0 else if suffix then 1 else 2)
      else if j < Q.principalPeriods+Q.alternatingPeriods then
        (if common then 1 else if suffix then 0 else 1)
      else (if common then 2 else if suffix then 1 else 0)
    ((foldChargeResidualAt M x Q I false j true).map f).sum +
      ((foldChargeResidualAt M x Q I true j true).map f).sum = (count : ℚ)*v := by
  have hflip : armHigherPivotPeriods Q true =
      ((armHigherPivotPeriods Q false).2,(armHigherPivotPeriods Q false).1) :=
    foldChargePeriods_flip Q false
  have hpar : armHigherRowParity j true = !(armHigherRowParity j false) :=
    foldChargeRowParity_flip j false
  by_cases hjκ : j < Q.principalPeriods
  · have hc (side : Bool) :
        (if side then (armHigherPivotPeriods Q false).1 else (armHigherPivotPeriods Q false).2).contains j = true :=
      List.contains_iff_mem.mpr ((foldChargePeriods_mem Q false side j).mpr (Or.inl hjκ))
    have hpr : (armHigherPivotPeriods Q false).1.contains j = true := by simpa using hc true
    have hpc : (armHigherPivotPeriods Q false).2.contains j = true := by simpa using hc false
    cases hcommon : decide (armModeRankMove M 1 ≤ (j : ℚ)*x+armHigherCellMid I ∧
      (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1+1) <;>
      cases hsuffix : decide (armModeRankMove M 1+1 ≤ (j : ℚ)*x+armHigherCellMid I ∧
        (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1+1+2*armModeRankSuffix M) <;>
      cases hb : armHigherRowParity j false <;>
      simp only [foldChargeResidualAt,hflip,hpar,hcommon,hsuffix,hb,hpr,hpc,hjκ,
        Bool.not_false,Bool.not_true,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,
        beq_true,beq_false,Bool.bne_true,Bool.bne_false,Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and,
        Bool.or_false,Bool.or_true,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,hf,Nat.cast_ofNat,add_zero,zero_add,zero_mul,one_mul] <;> ring
  · by_cases hjN : j < Q.principalPeriods+Q.alternatingPeriods
    · have hpr : (armHigherPivotPeriods Q false).1.contains j = armHigherRowParity j false := by
        cases hb : armHigherRowParity j false
        · apply Bool.of_not_eq_true
          intro hc
          rcases (foldChargePeriods_mem Q false true j).mp (List.contains_iff_mem.mp hc) with h | ⟨_,_,hp⟩
          · omega
          · simp_all
        · apply List.contains_iff_mem.mpr
          exact (foldChargePeriods_mem Q false true j).mpr (Or.inr ⟨by omega,hjN,hb⟩)
      have hpc : (armHigherPivotPeriods Q false).2.contains j = !(armHigherRowParity j false) := by
        cases hb : armHigherRowParity j false
        · apply List.contains_iff_mem.mpr
          exact (foldChargePeriods_mem Q false false j).mpr (Or.inr ⟨by omega,hjN,hb⟩)
        · apply Bool.of_not_eq_true
          intro hc
          rcases (foldChargePeriods_mem Q false false j).mp (List.contains_iff_mem.mp hc) with h | ⟨_,_,hp⟩
          · omega
          · simp_all
      cases hcommon : decide (armModeRankMove M 1 ≤ (j : ℚ)*x+armHigherCellMid I ∧
        (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1+1) <;>
        cases hsuffix : decide (armModeRankMove M 1+1 ≤ (j : ℚ)*x+armHigherCellMid I ∧
          (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1+1+2*armModeRankSuffix M) <;>
        cases hb : armHigherRowParity j false <;>
        simp only [foldChargeResidualAt,hflip,hpar,hcommon,hsuffix,hb,hpr,hpc,hjκ,hjN,
          Bool.not_false,Bool.not_true,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,
          beq_true,beq_false,Bool.bne_true,Bool.bne_false,Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and,
          Bool.or_false,Bool.or_true,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,hf,Nat.cast_ofNat,add_zero,zero_add,zero_mul,one_mul] <;> ring
    · have hc (side : Bool) :
          (if side then (armHigherPivotPeriods Q false).1 else (armHigherPivotPeriods Q false).2).contains j = false := by
        apply Bool.of_not_eq_true
        intro hc
        rcases (foldChargePeriods_mem Q false side j).mp (List.contains_iff_mem.mp hc) with h | ⟨_,h,_⟩ <;> omega
      have hpr : (armHigherPivotPeriods Q false).1.contains j = false := by simpa using hc true
      have hpc : (armHigherPivotPeriods Q false).2.contains j = false := by simpa using hc false
      cases hcommon : decide (armModeRankMove M 1 ≤ (j : ℚ)*x+armHigherCellMid I ∧
        (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1+1) <;>
        cases hsuffix : decide (armModeRankMove M 1+1 ≤ (j : ℚ)*x+armHigherCellMid I ∧
          (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1+1+2*armModeRankSuffix M) <;>
        cases hb : armHigherRowParity j false <;>
        simp only [foldChargeResidualAt,hflip,hpar,hcommon,hsuffix,hb,hpr,hpc,hjκ,hjN,
          Bool.not_false,Bool.not_true,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,
          beq_true,beq_false,Bool.bne_true,Bool.bne_false,Bool.and_false,Bool.and_true,Bool.false_and,Bool.true_and,
          Bool.or_false,Bool.or_true,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,hf,Nat.cast_ofNat,add_zero,zero_add,zero_mul,one_mul] <;> ring

private theorem foldChargeRows_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (f : ArmHigherResidualType → ℚ)
    (v : ArmHigherResidueCell → ℕ → ℚ)
    (hf : ∀ (I : ArmHigherResidueCell) (j : ℕ) (b border : Bool), f ⟨I,b,j,border⟩ = v I j) :
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    ((armHigherPivotTypes D M u x Q).1.map f).sum =
      ((armHigherResidueCells D M u x).map (fun I =>
        ((List.range number).map (fun j => (foldChargeRowFactor M x Q I j : ℚ)*v I j)).sum)).sum := by
  rw [foldChargeTypes_eq]
  dsimp only
  simp only [List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [←List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact foldChargeResidualAt_row_count M x Q I j f (v I j) (hf I j)

private theorem foldChargeCentered_row_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (weight : Fin 4 → ℕ) (anchor : ℕ) (hH : armHigherOrder D = 2) :
    let ts := armHigherPivotTypes D M u x (armHigherFoldShape M x)
    let potentials := armFoldChargePotentials D M u x weight anchor
    armHigherPivotCharge D M u x (armHigherFoldShape M x) potentials.1 potentials.2 =
      max 0 (3*(1+armModeRankSuffix M)+2*
        (ts.1.map (fun T => armHigherTypeMass T *
          ((armFoldChargePotential M x weight anchor T : ℚ)-3/2))).sum) := by
  dsimp only
  rw [foldChargeCentered_value D M u x weight anchor hH]
  simp only [List.map_append,List.sum_append]
  rw [←foldChargeCentered_side D M u x weight anchor]
  congr 1
  ring


private theorem foldChargeRowFactor_price (M : TranslatedArmMode) {x : ℚ}
    (I : ArmHigherResidueCell) (j : ℕ) (φ : ℚ)
    (hx : 0 < x) (hg : 0 ≤ armModeRankMove M 1)
    (hs : 0 ≤ armModeRankSuffix M) (hxhi : x < 2*armModeRankSuffix M)
    (hr₀ : 0 ≤ armHigherCellMid I) (hr₁ : armHigherCellMid I < x)
    (hprefix : (j : ℚ)*x+armHigherCellMid I < armModeRankMove M 1 → φ = 3) :
    let Q := armHigherFoldShape M x
    let node := (j : ℚ)*x+armHigherCellMid I
    let c := 1+armModeRankMove M 1
    let stop := c+2*armModeRankSuffix M
    (foldChargeRowFactor M x Q I j : ℚ)*(φ-3/2) =
      (if node < armModeRankMove M 1 then 3 else 0) +
      (if j = Q.principalPeriods-1 ∧ c ≤ node then φ-3/2 else 0) +
      (if j = Q.principalPeriods+Q.alternatingPeriods-1 ∧ stop ≤ node then φ-3/2 else 0) +
      (if Q.principalPeriods+Q.alternatingPeriods ≤ j ∧ node < stop then φ-3/2 else 0) := by
  let Q := armHigherFoldShape M x
  let k := Q.principalPeriods
  let N := Q.principalPeriods+Q.alternatingPeriods
  let node := (j : ℚ)*x+armHigherCellMid I
  let c := 1+armModeRankMove M 1
  let stop := c+2*armModeRankSuffix M
  have hk : 1 ≤ k := by dsimp [k,Q,armHigherFoldShape]; omega
  obtain ⟨hc₀,hc₁,ht₀,ht₁⟩ := foldChargeShape_bounds M hx hg hs
  change ((k-1 : ℕ) : ℚ)*x ≤ c at hc₀
  change c < (k : ℚ)*x at hc₁
  have hN : k ≤ N := by dsimp [N,k]; omega
  have hNpos : 1 ≤ N := by omega
  have hNsub : N-1 = (k-1)+Q.alternatingPeriods := by dsimp [N,k]; omega
  have hstop₀ : ((N-1 : ℕ) : ℚ)*x ≤ stop := by
    rw [hNsub,Nat.cast_add]
    dsimp [stop,c]
    nlinarith only [hc₀,ht₀]
  have hstop₁ : (k : ℚ)*x < stop := by
    have hks : (k : ℚ) = (k-1 : ℕ)+1 := by exact_mod_cast (show k=(k-1)+1 by omega)
    rw [hks]
    dsimp [stop]
    nlinarith only [hc₀,hxhi]
  have hbelow := foldChargePeriod_lt j k hx hr₀ hr₁
  change node < (k : ℚ)*x ↔ j < k at hbelow
  have hlast : c ≤ node → j < k → j=k-1 := by
    intro hcn hj
    by_contra hne
    have hj' : j < k-1 := by omega
    have hh := (foldChargePeriod_lt j (k-1) hx hr₀ hr₁).mpr hj'
    change node < ((k-1 : ℕ) : ℚ)*x at hh
    linarith
  have htail : stop ≤ node → j < N → j=N-1 := by
    intro hsn hj
    by_contra hne
    have hj' : j < N-1 := by omega
    have hh := (foldChargePeriod_lt j (N-1) hx hr₀ hr₁).mpr hj'
    change node < ((N-1 : ℕ) : ℚ)*x at hh
    linarith
  change (foldChargeRowFactor M x Q I j : ℚ)*(φ-3/2) =
    (if node < armModeRankMove M 1 then 3 else 0)+
    (if j=k-1 ∧ c≤node then φ-3/2 else 0)+
    (if j=N-1 ∧ stop≤node then φ-3/2 else 0)+
    (if N≤j ∧ node<stop then φ-3/2 else 0)
  have hfactor : foldChargeRowFactor M x Q I j =
      if j<k then (if armModeRankMove M 1≤node ∧ node<c then 0 else if c≤node ∧ node<stop then 1 else 2)
      else if j<N then (if armModeRankMove M 1≤node ∧ node<c then 1 else if c≤node ∧ node<stop then 0 else 1)
      else (if armModeRankMove M 1≤node ∧ node<c then 2 else if c≤node ∧ node<stop then 1 else 0) := by
    simp only [foldChargeRowFactor,decide_eq_true_eq]
    simp only [k,N,node,c,stop,add_comm 1 (armModeRankMove M 1)]
  rw [hfactor]
  by_cases hp : node < armModeRankMove M 1
  · have hφ := hprefix hp
    have hj : j<k := hbelow.mp (by dsimp [c] at hc₁; linarith)
    have hn : ¬N≤j := by omega
    have hcn : ¬c≤node := by dsimp [c]; linarith
    have hsn : ¬stop≤node := by linarith [hbelow.mpr hj]
    norm_num [hp,hφ,hj,hn,hcn,hsn,show ¬armModeRankMove M 1≤node by linarith]
  · by_cases hj : j<k
    · have hnj : ¬N≤j := by omega
      have hsn : ¬stop≤node := by linarith [hbelow.mpr hj]
      by_cases hcn : c≤node
      · have hjl := hlast hcn hj
        have hnco : ¬node<c := by linarith
        have he : j=k-1 ∧ c≤node := ⟨hjl,hcn⟩
        have he₂ : ¬(j=N-1 ∧ stop≤node) := fun hh => hsn hh.2
        have he₃ : ¬(N≤j ∧ node<stop) := fun hh => hnj hh.1
        simp only [if_pos hj,if_neg (show ¬(armModeRankMove M 1≤node ∧ node<c) from fun hh => hnco hh.2),
          if_pos (show c≤node ∧ node<stop from ⟨hcn,by linarith⟩),
          if_neg hp,if_pos he,if_neg he₂,if_neg he₃,Nat.cast_one,one_mul,zero_add,add_zero]
      · have hco : node<c := lt_of_not_ge hcn
        have hgp : armModeRankMove M 1≤node := le_of_not_gt hp
        simp [hp,hj,hnj,hsn,hcn,hco,hgp]
    · have hnc : c<node := lt_of_lt_of_le hc₁ (le_of_not_gt (fun hh => hj (hbelow.mp hh)))
      have hco : ¬node<c := by linarith
      have hcn : c≤node := hnc.le
      have hjl : j≠k-1 := by omega
      by_cases hjN : j<N
      · have hnj : ¬N≤j := by omega
        by_cases hns : node<stop
        · simp [hp,hj,hjN,hnj,hjl,hco,hcn,hns,show ¬stop≤node by linarith]
        · have hsn : stop≤node := le_of_not_gt hns
          have hjt := htail hsn hjN
          have he : j=N-1 ∧ stop≤node := ⟨hjt,hsn⟩
          have he₁ : ¬(j=k-1 ∧ c≤node) := fun hh => hjl hh.1
          have he₃ : ¬(N≤j ∧ node<stop) := fun hh => hnj hh.1
          simp only [if_neg hj,if_pos hjN,if_neg (show ¬(armModeRankMove M 1≤node ∧ node<c) from fun hh => hco hh.2),
            if_neg (show ¬(c≤node ∧ node<stop) from fun hh => hns hh.2),if_neg hp,
            if_neg he₁,if_pos he,if_neg he₃,Nat.cast_one,one_mul,zero_add,add_zero]
      · have hnj : N≤j := by omega
        have hjt : j≠N-1 := by omega
        by_cases hns : node<stop <;> simp [hp,hj,hjN,hnj,hjl,hjt,hco,hcn,hns]


private theorem foldChargeSum_swap {α β : Type} (as : List α) (bs : List β) (f : α → β → ℚ) :
    (as.map (fun a => (bs.map (f a)).sum)).sum =
      (bs.map (fun b => (as.map (fun a => f a b)).sum)).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,←List.sum_map_add]

private theorem foldChargeRange_single (n k : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map (fun j => if j=k then f j else 0)).sum =
      if k<n then f k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,ih]
    by_cases h : n=k
    · subst k
      simp
    · by_cases hk : k<n
      · simp [h,hk,show k<n+1 by omega]
      · have hn : ¬k<n+1 := by omega
        simp [h,hk,hn]

private theorem foldChargePrefix_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n : ℕ) {x : ℚ} (hx : 0<x) (hg : 0≤armModeRankMove M 1)
    (hgn : armModeRankMove M 1≤(n : ℚ)*x)
    (hclip : ∀ lo hi : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi hi-max I.lo lo))).sum = max 0 (min x hi-max 0 lo)) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      ((List.range n).map (fun j : ℕ => if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0)).sum)).sum =
      3*armModeRankMove M 1 := by
  have hcell (j : ℕ) :
      ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
        (if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0))).sum =
          3*max 0 (min x (armModeRankMove M 1-(j : ℚ)*x)) := by
    calc
      _ = ((armHigherResidueCells D M u x).map (fun I => 3*
          max 0 (min I.hi (armModeRankMove M 1-(j : ℚ)*x)-max I.lo 0))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro I hI
        obtain ⟨hlo,hwidth,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
        have hmid : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
        have hcut := foldChargeTranslated_no_cut D M u hx hI (armModeRankMove M 1)
          (Or.inr (foldChargeEndpoint_cut D M x _ (Or.inl rfl))) (-(j : ℤ))
        have hshift : armModeRankMove M 1+((-(j : ℤ) : ℤ) : ℚ)*x = armModeRankMove M 1-(j : ℚ)*x := by push_cast; ring
        rw [hshift] at hcut
        have hc := foldChargeCell_clip I 0 (armModeRankMove M 1-(j : ℚ)*x) hwidth (Or.inl hlo) hcut
        rw [←hc]
        by_cases hp : (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1
        · rw [if_pos hp,if_pos ⟨hmid,by linarith⟩]; ring
        · rw [if_neg hp,if_neg (by intro hh; exact hp (by linarith only [hh.2]))]; ring
      _ = 3*max 0 (min x (armModeRankMove M 1-(j : ℚ)*x)) := by
        rw [List.sum_map_mul_left,hclip]
        simp
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I =>
        ((List.range n).map (fun j : ℕ => (I.hi-I.lo)*
          (if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0))).sum)).sum := by
      simp only [List.sum_map_mul_left]
    _ = ((List.range n).map (fun j : ℕ => ((armHigherResidueCells D M u x).map (fun I =>
        (I.hi-I.lo)*(if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0))).sum)).sum :=
      foldChargeSum_swap _ _ _
    _ = ((List.range n).map (fun j : ℕ => 3*max 0 (min x (armModeRankMove M 1-(j : ℚ)*x)))).sum := by
      simp only [hcell]
    _ = 3*((List.range n).map (fun j : ℕ => max 0
        (min (armModeRankMove M 1) (((j+1 : ℕ) : ℚ)*x)-max 0 ((j : ℚ)*x)))).sum := by
      rw [List.sum_map_mul_left]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [max_eq_right (mul_nonneg (Nat.cast_nonneg j) hx.le),←min_sub_sub_right]
      have hstep : (((j+1 : ℕ) : ℚ)*x)-(j : ℚ)*x=x := by push_cast; ring
      rw [hstep,min_comm]
    _ = 3*armModeRankMove M 1 := by
      rw [foldChargeTiles_sum n hx (by norm_num) hg hgn]
      ring


private theorem foldChargeRange_single_active (n k : ℕ) (f : ℕ → ℚ)
    {x r stop : ℚ} (hx : 0<x) (hr : 0≤r) (hstop : stop≤(n : ℚ)*x) :
    ((List.range n).map (fun j => if j=k then (if (j : ℚ)*x+r<stop then f j else 0) else 0)).sum =
      if (k : ℚ)*x+r<stop then f k else 0 := by
  rw [foldChargeRange_single]
  by_cases hk : k<n
  · rw [if_pos hk]
  · have hnk : (n : ℚ)≤k := by exact_mod_cast (show n≤k by omega)
    have hn : ¬(k : ℚ)*x+r<stop := by nlinarith only [hnk,hx,hr,hstop]
    rw [if_neg hk,if_neg hn]

private theorem foldChargePhysical_sum (n N : ℕ) (f : ℕ → ℚ)
    {x r stop : ℚ} (hx : 0<x) (hr : 0≤r) (hstop : stop≤(n : ℚ)*x)
    (hupper : stop≤((N : ℚ)+2)*x) :
    ((List.range n).map (fun j => if N≤j ∧ (j : ℚ)*x+r<stop then f j else 0)).sum =
      (if (N : ℚ)*x+r<stop then f N else 0)+
        (if ((N+1 : ℕ) : ℚ)*x+r<stop then f (N+1) else 0) := by
  calc
    _ = ((List.range n).map (fun j =>
        (if j=N then (if (j : ℚ)*x+r<stop then f j else 0) else 0)+
        (if j=N+1 then (if (j : ℚ)*x+r<stop then f j else 0) else 0))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      by_cases hj : j=N
      · subst j; simp
      · by_cases hj' : j=N+1
        · subst j; simp
        · by_cases hNj : N≤j
          · have hNj' : (N : ℚ)+2≤j := by exact_mod_cast (show N+2≤j by omega)
            have hns : ¬(j : ℚ)*x+r<stop := by nlinarith only [hNj',hx,hr,hupper]
            simp [hj,hj',hns]
          · simp [hj,hj',hNj]
    _ = _ := by
      rw [List.sum_map_add,foldChargeRange_single_active n N f hx hr hstop,
        foldChargeRange_single_active n (N+1) f hx hr hstop]

private theorem foldChargeBoundary_sum (n k N : ℕ) (f : ℕ → ℚ)
    {x r c stop : ℚ} (hx : 0<x) (hr : 0≤r)
    (hk : 1≤k) (hkN : k≤N) (hNn : N≤n)
    (hstop : stop≤(n : ℚ)*x) (hupper : stop≤((N : ℚ)+2)*x) :
    ((List.range n).map (fun j =>
      (if j=k-1 ∧ c≤(j : ℚ)*x+r then f j else 0)+
      (if j=N-1 ∧ stop≤(j : ℚ)*x+r then f j else 0)+
      (if N≤j ∧ (j : ℚ)*x+r<stop then f j else 0))).sum =
      (if c≤((k-1 : ℕ) : ℚ)*x+r then f (k-1) else 0)+
      (if stop≤((N-1 : ℕ) : ℚ)*x+r then f (N-1) else 0)+
      (if (N : ℚ)*x+r<stop then f N else 0)+
      (if ((N+1 : ℕ) : ℚ)*x+r<stop then f (N+1) else 0) := by
  simp only [ite_and,List.sum_map_add]
  have hphys := foldChargePhysical_sum n N f hx hr hstop hupper
  simp only [ite_and] at hphys
  rw [foldChargeRange_single,foldChargeRange_single,hphys]
  rw [if_pos (show k-1<n by omega),if_pos (show N-1<n by omega)]
  ring


private theorem foldChargeCoordinates (M : TranslatedArmMode) {x : ℚ}
    (hx : 0<x) (hg : 0≤armModeRankMove M 1) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let base := (first : ℚ)*x
    let δ := 1+armModeRankMove M 1-base
    let small := 2*armModeRankSuffix M-(⌊2*armModeRankSuffix M/x⌋ : ℚ)*x
    0≤δ ∧ δ<x ∧ 0≤small ∧ small<x ∧
      (⌊(1+armModeRankMove M 1)/x⌋ : ℚ)*x=base ∧
      armFoldChargeInterval M x =
        if ⌊2*armModeRankSuffix M/x⌋%2=0 then (base+δ,base+δ+small)
        else (base+δ+small,base+δ+x) := by
  let c := 1+armModeRankMove M 1
  have hc : 0≤c/x := div_nonneg (by dsimp [c]; linarith) hx.le
  have hc₀ := (le_div_iff₀ hx).mp (Nat.floor_le hc)
  have hc₁ := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (c/x))
  have hs₀ := (le_div_iff₀ hx).mp (Int.floor_le (2*armModeRankSuffix M/x))
  have hs₁ := (div_lt_iff₀ hx).mp (Int.lt_floor_add_one (2*armModeRankSuffix M/x))
  have hfloor := Int.natCast_floor_eq_floor hc
  have hfloorq : (⌊c/x⌋ : ℚ)=(⌊c/x⌋₊ : ℚ) := by rw [←hfloor]; simp
  dsimp only
  refine ⟨by dsimp [c] at hc₀; linarith,by dsimp [c] at hc₁; nlinarith,
    by linarith only [hs₀],by nlinarith only [hs₁],?_,?_⟩
  · change (⌊c/x⌋ : ℚ)*x=(⌊c/x⌋₊ : ℚ)*x
    rw [hfloorq]
  · unfold armFoldChargeInterval
    dsimp only
    split_ifs <;> congr 1 <;> ring

private theorem foldChargeRange_bounds (M : TranslatedArmMode) {x : ℚ}
    (hx : 0<x) (hg : 0≤armModeRankMove M 1) (hs : 0≤armModeRankSuffix M) :
    let Q := armHigherFoldShape M x
    let N := Q.principalPeriods+Q.alternatingPeriods
    let stop := 1+armModeRankMove M 1+2*armModeRankSuffix M
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) N
    1≤Q.principalPeriods ∧ N≤number ∧ stop<(number : ℚ)*x ∧
      stop<((N : ℚ)+2)*x := by
  let Q := armHigherFoldShape M x
  let N := Q.principalPeriods+Q.alternatingPeriods
  let stop := 1+armModeRankMove M 1+2*armModeRankSuffix M
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) N
  have hk : 1≤Q.principalPeriods := by dsimp [Q,armHigherFoldShape]; omega
  have hn : N≤number := le_max_right _ _
  have hn' : ⌊stop/x⌋₊+1≤number := by dsimp [number,stop]; simpa only [add_comm 1 (armModeRankMove M 1)] using le_max_left (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) N
  have hnq : (⌊stop/x⌋₊ : ℚ)+1≤number := by exact_mod_cast hn'
  have hfloor := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (stop/x))
  obtain ⟨hc₀,hc₁,ht₀,ht₁⟩ := foldChargeShape_bounds M hx hg hs
  have hNq : (N : ℚ)=(Q.principalPeriods : ℚ)+(Q.alternatingPeriods : ℚ) := by dsimp [N]; push_cast; rfl
  refine ⟨hk,hn,?_,?_⟩
  · nlinarith only [hnq,hfloor,hx]
  · change stop<((N : ℚ)+2)*x
    rw [hNq]
    dsimp [stop,Q] at *
    nlinarith only [hc₁,ht₁]


private theorem foldChargeAnchor_local (M : TranslatedArmMode) (x : ℚ) (preferred : ℕ) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let base := (first : ℚ)*x
    let E := armFoldChargeInterval M x
    armFoldChargeAnchor M x preferred = first+
      (if E.2-base≤x then 0 else if x≤E.1-base then 1 else preferred) := by
  dsimp only
  unfold armFoldChargeAnchor
  dsimp only
  have hhi : (armFoldChargeInterval M x).2≤((⌊(1+armModeRankMove M 1)/x⌋₊+1 : ℕ) : ℚ)*x ↔
      (armFoldChargeInterval M x).2-(⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)*x≤x := by push_cast; constructor <;> intro h <;> linarith
  have hlo : ((⌊(1+armModeRankMove M 1)/x⌋₊+1 : ℕ) : ℚ)*x≤(armFoldChargeInterval M x).1 ↔
      x≤(armFoldChargeInterval M x).1-(⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)*x := by push_cast; constructor <;> intro h <;> linarith
  simp only [hhi,hlo]
  split_ifs <;> simp

private theorem foldChargePotential_local (M : TranslatedArmMode) (x : ℚ)
    (weight : Fin 4 → ℕ) (preferred d : ℕ) (T : ArmHigherResidualType)
    (hnode : armModeRankMove M 1≤foldChargeNode x T)
    (hperiod : foldChargePeriod M x T=⌊(1+armModeRankMove M 1)/x⌋₊+d) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let base := (first : ℚ)*x
    let E := armFoldChargeInterval M x
    let anchor := if E.2-base≤x then 0 else if x≤E.1-base then 1 else preferred
    let r := armHigherCellMid T.cell
    let index : Fin 4 := ⟨(2*d+(if r<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩
    armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) T =
      if E.1-base≤(d : ℚ)*x+r ∧ (d : ℚ)*x+r<E.2-base then weight index
      else if d=anchor then 1 else 2 := by
  dsimp only
  rw [foldChargePotential_eq,if_neg (not_lt_of_ge hnode),foldChargeAnchor_local]
  have hE : ((armFoldChargeInterval M x).1≤foldChargeFoldNode M x T ∧
      foldChargeFoldNode M x T<(armFoldChargeInterval M x).2) ↔
      (armFoldChargeInterval M x).1-(⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)*x≤(d : ℚ)*x+armHigherCellMid T.cell ∧
      (d : ℚ)*x+armHigherCellMid T.cell<(armFoldChargeInterval M x).2-(⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)*x := by
    unfold foldChargeFoldNode
    rw [hperiod]
    push_cast
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  simp only [hE]
  unfold foldChargeIndex
  dsimp only
  simp only [hperiod,Nat.add_sub_cancel_left,Nat.add_left_cancel_iff]


private theorem foldChargePeriod_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x) (I : ArmHigherResidueCell)
    (hI : I∈armHigherResidueCells D M u x) :
    let Q := armHigherFoldShape M x
    let k := Q.principalPeriods
    let N := k+Q.alternatingPeriods
    let c := 1+armModeRankMove M 1
    let stop := c+2*armModeRankSuffix M
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) N
    let φ := fun j : ℕ => (armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) ⟨I,false,j,false⟩ : ℚ)
    ((List.range number).map (fun j => (foldChargeRowFactor M x Q I j : ℚ)*(φ j-3/2))).sum =
      ((List.range number).map (fun j : ℕ => if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0)).sum+
      ((if c≤((k-1 : ℕ) : ℚ)*x+armHigherCellMid I then φ (k-1)-3/2 else 0)+
      (if stop≤((N-1 : ℕ) : ℚ)*x+armHigherCellMid I then φ (N-1)-3/2 else 0)+
      (if (N : ℚ)*x+armHigherCellMid I<stop then φ N-3/2 else 0)+
      (if ((N+1 : ℕ) : ℚ)*x+armHigherCellMid I<stop then φ (N+1)-3/2 else 0)) := by
  let Q := armHigherFoldShape M x
  let k := Q.principalPeriods
  let N := k+Q.alternatingPeriods
  let c := 1+armModeRankMove M 1
  let stop := c+2*armModeRankSuffix M
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) N
  let φ := fun j : ℕ => (armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) ⟨I,false,j,false⟩ : ℚ)
  have hM := hFold.1.2.1
  have hx : 0<x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have hxhi : x<2*armModeRankSuffix M := hFold.2.2.2.1
  obtain ⟨hlo,hwidth,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hr₀ : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  have hr₁ : armHigherCellMid I<x := by unfold armHigherCellMid; linarith
  obtain ⟨hk,hNn,hstop,hupper⟩ := foldChargeRange_bounds M hx hg hs
  have hpoint (j : ℕ) := foldChargeRowFactor_price M I j (φ j) hx hg hs hxhi hr₀ hr₁
    (by intro hp; dsimp only [φ,armFoldChargePotential]; rw [if_pos hp]; norm_num)
  change ((List.range number).map (fun j => (foldChargeRowFactor M x Q I j : ℚ)*(φ j-3/2))).sum = _
  calc
    _ = ((List.range number).map (fun j : ℕ =>
        (if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0)+
        ((if j=k-1 ∧ c≤(j : ℚ)*x+armHigherCellMid I then φ j-3/2 else 0)+
        (if j=N-1 ∧ stop≤(j : ℚ)*x+armHigherCellMid I then φ j-3/2 else 0)+
        (if N≤j ∧ (j : ℚ)*x+armHigherCellMid I<stop then φ j-3/2 else 0)))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [hpoint j]
      ring
    _ = _ := by
      rw [List.sum_map_add,foldChargeBoundary_sum number k N (fun j => φ j-3/2)
        hx hr₀ hk (show k≤N by dsimp [N]; omega) hNn hstop.le hupper.le]


private theorem foldChargePeriod_four (M : TranslatedArmMode) (x : ℚ)
    (I : ArmHigherResidueCell) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let Q := armHigherFoldShape M x
    let N := Q.principalPeriods+Q.alternatingPeriods
    foldChargePeriod M x ⟨I,false,first,false⟩=first ∧
      foldChargePeriod M x ⟨I,false,N,false⟩=first+1 ∧
      foldChargePeriod M x ⟨I,false,N+1,false⟩=first+2 ∧
      foldChargePeriod M x ⟨I,false,N-1,false⟩=N-1 := by
  dsimp only [foldChargePeriod,armHigherFoldShape]
  simp only [add_comm (armModeRankMove M 1) 1]
  split_ifs <;> omega

private theorem foldChargeTail_two (M : TranslatedArmMode) {x : ℚ}
    (hx : 0<x) (hs : 0≤armModeRankSuffix M) (hxhi : x<2*armModeRankSuffix M)
    (he : ⌊2*armModeRankSuffix M/x⌋%2=0) :
    2≤(armHigherFoldShape M x).alternatingPeriods := by
  have hq : (1 : ℚ)≤2*armModeRankSuffix M/x := by
    apply (le_div_iff₀ hx).mpr
    linarith only [hxhi]
  have hk : 1≤⌊2*armModeRankSuffix M/x⌋₊ := Nat.le_floor hq
  have hnonneg : 0≤2*armModeRankSuffix M/x := div_nonneg (by linarith only [hs]) hx.le
  have hcast := Int.natCast_floor_eq_floor hnonneg
  have hmod : ⌊2*armModeRankSuffix M/x⌋₊%2=0 := by rw [←hcast] at he; omega
  dsimp only [armHigherFoldShape]
  omega

private theorem foldChargePotential_after (M : TranslatedArmMode) {x : ℚ}
    (weight : Fin 4 → ℕ) (preferred : ℕ) (T : ArmHigherResidualType)
    (hx : 0<x) (hg : 0≤armModeRankMove M 1) (hp : preferred≤1)
    (hr : 0≤armHigherCellMid T.cell)
    (hnode : armModeRankMove M 1≤foldChargeNode x T)
    (hperiod : ⌊(1+armModeRankMove M 1)/x⌋₊+2≤foldChargePeriod M x T) :
    armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) T=2 := by
  have hab := foldChargeAnchor_bounds M x preferred hp
  obtain ⟨_,hehi⟩ := foldChargeInterval_periods M hx hg
  have hper : (⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)+2≤(foldChargePeriod M x T : ℚ) := by exact_mod_cast hperiod
  have hE : ¬((armFoldChargeInterval M x).1≤foldChargeFoldNode M x T ∧
      foldChargeFoldNode M x T<(armFoldChargeInterval M x).2) := by
    intro hh
    unfold foldChargeFoldNode at hh
    nlinarith only [hh.2,hehi,hper,hx,hr]
  have hne : foldChargePeriod M x T≠armFoldChargeAnchor M x preferred := by omega
  rw [foldChargePotential_eq,if_neg (not_lt_of_ge hnode),if_neg hE,if_neg hne]


private theorem foldChargeCentered_period_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (weight : Fin 4 → ℕ) (anchor : ℕ) (hH : armHigherOrder D=2) :
    let Q := armHigherFoldShape M x
    let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
      (Q.principalPeriods+Q.alternatingPeriods)
    let potentials := armFoldChargePotentials D M u x weight anchor
    armHigherPivotCharge D M u x Q potentials.1 potentials.2 =
      max 0 (3*(1+armModeRankSuffix M)+
        ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
          ((List.range number).map (fun j : ℕ => (foldChargeRowFactor M x Q I j : ℚ)*
            ((armFoldChargePotential M x weight anchor ⟨I,false,j,false⟩ : ℚ)-3/2))).sum)).sum) := by
  have hrows := foldChargeRows_sum D M u x (armHigherFoldShape M x)
    (fun T => armHigherTypeMass T*((armFoldChargePotential M x weight anchor T : ℚ)-3/2))
    (fun I j => (I.hi-I.lo)/2*((armFoldChargePotential M x weight anchor ⟨I,false,j,false⟩ : ℚ)-3/2))
    (fun _ _ _ _ => rfl)
  dsimp only
  rw [foldChargeCentered_row_value D M u x weight anchor hH]
  congr 1
  congr 1
  rw [hrows]
  simp only [←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  ring


private theorem foldChargeBoundary_values (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x) (hp : preferred≤1)
    (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let base := (first : ℚ)*x
    let Q := armHigherFoldShape M x
    let N := Q.principalPeriods+Q.alternatingPeriods
    let E := armFoldChargeInterval M x
    let r := armHigherCellMid I
    let anchor := if E.2-base≤x then 0 else if x≤E.1-base then 1 else preferred
    let index := fun d : ℕ => (⟨(2*d+(if r<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let χ := fun d : ℕ => if E.1-base≤(d : ℚ)*x+r ∧ (d : ℚ)*x+r<E.2-base then weight (index d)
      else if d=anchor then 1 else 2
    let φ := fun j : ℕ => armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) ⟨I,false,j,false⟩
    (1+armModeRankMove M 1≤(first : ℚ)*x+r → φ first=χ 0) ∧
      φ N=χ 1 ∧ φ (N+1)=2 := by
  let first := ⌊(1+armModeRankMove M 1)/x⌋₊
  let Q := armHigherFoldShape M x
  let N := Q.principalPeriods+Q.alternatingPeriods
  have hM := hFold.1.2.1
  have hx : 0<x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  obtain ⟨hlo,hwidth,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hr : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  obtain ⟨hf₀,hf₁,hf₂,_⟩ := foldChargePeriod_four M x I
  have hk : Q.principalPeriods=first+1 := by simp [Q,first,armHigherFoldShape,add_comm]
  have hκN : Q.principalPeriods≤N := by dsimp [N]; omega
  have hκNq : (Q.principalPeriods : ℚ)≤N := by exact_mod_cast hκN
  have hκNq' : (Q.principalPeriods : ℚ)≤(N+1 : ℕ) := by exact_mod_cast (show Q.principalPeriods≤N+1 by omega)
  have hc : 1+armModeRankMove M 1<(Q.principalPeriods : ℚ)*x :=
    (foldChargeShape_bounds M hx hg (armModeRankSuffix_pos M hM).le).2.1
  have hnodeN : armModeRankMove M 1≤foldChargeNode x ⟨I,false,N,false⟩ := by
    change armModeRankMove M 1≤(N : ℚ)*x+armHigherCellMid I
    nlinarith only [hc,hκNq,hx,hr]
  have hnodeN' : armModeRankMove M 1≤foldChargeNode x ⟨I,false,N+1,false⟩ := by
    change armModeRankMove M 1≤((N+1 : ℕ) : ℚ)*x+armHigherCellMid I
    nlinarith only [hc,hκNq',hx,hr]
  dsimp only
  constructor
  · intro hfirst
    have hn : armModeRankMove M 1≤foldChargeNode x ⟨I,false,first,false⟩ := by
      change armModeRankMove M 1≤(first : ℚ)*x+armHigherCellMid I
      linarith only [hfirst]
    exact foldChargePotential_local M x weight preferred 0 ⟨I,false,first,false⟩ hn (by simpa only [Nat.add_zero] using hf₀)
  constructor
  · exact foldChargePotential_local M x weight preferred 1 ⟨I,false,N,false⟩ hnodeN hf₁
  · exact foldChargePotential_after M weight preferred ⟨I,false,N+1,false⟩ hx hg hp hr hnodeN' (by rw [hf₂])


private theorem foldChargeBoundary_coordinates (M : TranslatedArmMode) {x : ℚ}
    (hx : 0<x) (hs : 0≤armModeRankSuffix M) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let δ := 1+armModeRankMove M 1-(first : ℚ)*x
    let small := 2*armModeRankSuffix M-(⌊2*armModeRankSuffix M/x⌋ : ℚ)*x
    let Q := armHigherFoldShape M x
    let N := Q.principalPeriods+Q.alternatingPeriods
    let stop := 1+armModeRankMove M 1+2*armModeRankSuffix M
    stop-((N-1 : ℕ) : ℚ)*x = (if ⌊2*armModeRankSuffix M/x⌋%2=0 then δ+small else δ+small+x) ∧
      stop-(N : ℚ)*x = (if ⌊2*armModeRankSuffix M/x⌋%2=0 then δ+small-x else δ+small) ∧
      stop-((N+1 : ℕ) : ℚ)*x = (if ⌊2*armModeRankSuffix M/x⌋%2=0 then δ+small-2*x else δ+small-x) := by
  let first := ⌊(1+armModeRankMove M 1)/x⌋₊
  let δ := 1+armModeRankMove M 1-(first : ℚ)*x
  let small := 2*armModeRankSuffix M-(⌊2*armModeRankSuffix M/x⌋ : ℚ)*x
  let Q := armHigherFoldShape M x
  let N := Q.principalPeriods+Q.alternatingPeriods
  let stop := 1+armModeRankMove M 1+2*armModeRankSuffix M
  have hk : Q.principalPeriods=first+1 := by simp [Q,first,armHigherFoldShape,add_comm]
  have hN : N=first+1+Q.alternatingPeriods := by dsimp [N]; rw [hk]
  have hNm : N-1=first+Q.alternatingPeriods := by omega
  have hNq : (N : ℚ)=(first : ℚ)+1+(Q.alternatingPeriods : ℚ) := by rw [hN]; push_cast; rfl
  have hNmq : ((N-1 : ℕ) : ℚ)=(first : ℚ)+(Q.alternatingPeriods : ℚ) := by rw [hNm]; push_cast; rfl
  have hNp : ((N+1 : ℕ) : ℚ)=(first : ℚ)+2+(Q.alternatingPeriods : ℚ) := by rw [hN]; push_cast; ring
  have ht := foldChargeInterval_tail_eq M hx hs
  have ht' : stop-(Q.alternatingPeriods : ℚ)*x =
      if ⌊2*armModeRankSuffix M/x⌋%2=0 then 1+armModeRankMove M 1+small else 1+armModeRankMove M 1+small+x := by
    by_cases he : ⌊2*armModeRankSuffix M/x⌋%2=0
    · simpa only [armFoldChargeInterval,he,ite_true,Prod.snd] using ht
    · simpa only [armFoldChargeInterval,he,ite_false,Prod.fst] using ht
  change stop-((N-1 : ℕ) : ℚ)*x = _ ∧ stop-(N : ℚ)*x = _ ∧ stop-((N+1 : ℕ) : ℚ)*x = _
  rw [hNmq,hNq,hNp]
  try dsimp only [δ]
  split_ifs at ht' ⊢
  all_goals
    refine ⟨?_,?_,?_⟩ <;> dsimp only [small,first] at * <;> nlinarith only [ht']

private theorem foldChargeVirtual_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x) (hp : preferred≤1)
    (he : ⌊2*armModeRankSuffix M/x⌋%2=0)
    (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
    let Q := armHigherFoldShape M x
    let N := Q.principalPeriods+Q.alternatingPeriods
    1+armModeRankMove M 1+2*armModeRankSuffix M≤((N-1 : ℕ) : ℚ)*x+armHigherCellMid I →
      armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) ⟨I,false,N-1,false⟩=2 := by
  let Q := armHigherFoldShape M x
  let N := Q.principalPeriods+Q.alternatingPeriods
  have hM := hFold.1.2.1
  have hx : 0<x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  have ht := foldChargeTail_two M hx hs hFold.2.2.2.1 he
  have hk : Q.principalPeriods=⌊(1+armModeRankMove M 1)/x⌋₊+1 := by simp [Q,armHigherFoldShape,add_comm]
  have hn : ⌊(1+armModeRankMove M 1)/x⌋₊+2≤N-1 := by change 2≤Q.alternatingPeriods at ht; dsimp [N]; omega
  have hf : foldChargePeriod M x ⟨I,false,N-1,false⟩=N-1 := (foldChargePeriod_four M x I).2.2.2
  obtain ⟨hlo,hwidth,_⟩ := armHigherResidueCells_bounds D M u hx hI
  have hr : 0≤armHigherCellMid I := by unfold armHigherCellMid; linarith
  dsimp only
  intro hnode
  refine foldChargePotential_after M weight preferred ⟨I,false,N-1,false⟩ hx hg hp hr ?_ ?_
  · change armModeRankMove M 1≤((N-1 : ℕ) : ℚ)*x+armHigherCellMid I
    linarith only [hnode,hs]
  · simpa only [hf] using hn


private theorem foldChargeBoundary_price (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x) (hp : preferred≤1)
    (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let Q := armHigherFoldShape M x
    let N := Q.principalPeriods+Q.alternatingPeriods
    let c := 1+armModeRankMove M 1
    let stop := c+2*armModeRankSuffix M
    let r := armHigherCellMid I
    let E := armFoldChargeInterval M x
    let index := fun d : ℕ => (⟨(2*d+(if r<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let φ := fun j : ℕ => (armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) ⟨I,false,j,false⟩ : ℚ)
    (if c≤(first : ℚ)*x+r then φ first-3/2 else 0)+
      (if stop≤((N-1 : ℕ) : ℚ)*x+r then φ (N-1)-3/2 else 0)+
      (if (N : ℚ)*x+r<stop then φ N-3/2 else 0)+
      (if ((N+1 : ℕ) : ℚ)*x+r<stop then φ (N+1)-3/2 else 0) =
      (if E.1≤(first : ℚ)*x+r ∧ (first : ℚ)*x+r<E.2 then (weight (index 0) : ℚ)-3/2 else 0)+
      (if E.1≤((first : ℚ)+1)*x+r ∧ ((first : ℚ)+1)*x+r<E.2 then (weight (index 1) : ℚ)-3/2 else 0) := by
  let first := ⌊(1+armModeRankMove M 1)/x⌋₊
  let Q := armHigherFoldShape M x
  let N := Q.principalPeriods+Q.alternatingPeriods
  let c := 1+armModeRankMove M 1
  let stop := c+2*armModeRankSuffix M
  let r := armHigherCellMid I
  let base := (first : ℚ)*x
  let δ := c-base
  let small := 2*armModeRankSuffix M-(⌊2*armModeRankSuffix M/x⌋ : ℚ)*x
  let E := armFoldChargeInterval M x
  let lo := E.1-base
  let hi := E.2-base
  let a : ℕ := if hi≤x then 0 else if x≤lo then 1 else preferred
  let index := fun d : ℕ => (⟨(2*d+(if r<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
  let w₀ : ℚ := weight (index 0)
  let w₁ : ℚ := weight (index 1)
  let φ₀ : ℚ := if lo≤r ∧ r<hi then w₀ else if a=0 then 1 else 2
  let φ₁ : ℚ := if lo≤x+r ∧ x+r<hi then w₁ else if a=1 then 1 else 2
  let φ := fun j : ℕ => (armFoldChargePotential M x weight (armFoldChargeAnchor M x preferred) ⟨I,false,j,false⟩ : ℚ)
  have hM := hFold.1.2.1
  have hx : 0<x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  obtain ⟨hlo,hwidth,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  have hr₀ : 0≤r := by dsimp [r,armHigherCellMid]; linarith
  have hr₁ : r<x := by dsimp [r,armHigherCellMid]; linarith
  obtain ⟨hδ₀,hδ₁,hs₀,hs₁,_,hE⟩ := foldChargeCoordinates M hx hg
  change 0≤δ at hδ₀
  change δ<x at hδ₁
  change 0≤small at hs₀
  change small<x at hs₁
  obtain ⟨ht₀,ht₁,ht₂⟩ := foldChargeBoundary_coordinates M hx hs
  change stop-((N-1 : ℕ) : ℚ)*x = _ at ht₀
  change stop-(N : ℚ)*x = _ at ht₁
  change stop-((N+1 : ℕ) : ℚ)*x = _ at ht₂
  obtain ⟨hv₀,hv₁,hv₂⟩ := foldChargeBoundary_values D M u weight preferred hFold hp I hI
  have hφ₀ : c≤(first : ℚ)*x+r → φ first=φ₀ := by
    intro hh
    simpa [φ,φ₀,a,lo,hi,w₀,index,base,first,r,eq_comm] using congrArg (fun v : ℕ => (v : ℚ)) (hv₀ hh)
  have hφ₁ : φ N=φ₁ := by
    simpa [φ,φ₁,a,lo,hi,w₁,index,base,first,r,eq_comm] using congrArg (fun v : ℕ => (v : ℚ)) hv₁
  have hφ₂ : φ (N+1)=2 := by
    simpa only [φ,Nat.cast_ofNat] using congrArg (fun v : ℕ => (v : ℚ)) hv₂
  have hfirst : c≤(first : ℚ)*x+r ↔ δ≤r := by dsimp [δ,base]; constructor <;> intro hh <;> linarith
  have hE₀ : (E.1≤(first : ℚ)*x+r ∧ (first : ℚ)*x+r<E.2) ↔ lo≤r ∧ r<hi := by
    dsimp [lo,hi,base]; constructor <;> intro hh <;> constructor <;> linarith only [hh.1,hh.2]
  have hE₁ : (E.1≤((first : ℚ)+1)*x+r ∧ ((first : ℚ)+1)*x+r<E.2) ↔ lo≤x+r ∧ x+r<hi := by
    dsimp [lo,hi,base]; constructor <;> intro hh <;> constructor <;> linarith only [hh.1,hh.2]
  change (if c≤(first : ℚ)*x+r then φ first-3/2 else 0)+
      (if stop≤((N-1 : ℕ) : ℚ)*x+r then φ (N-1)-3/2 else 0)+
      (if (N : ℚ)*x+r<stop then φ N-3/2 else 0)+
      (if ((N+1 : ℕ) : ℚ)*x+r<stop then φ (N+1)-3/2 else 0) =
    (if E.1≤(first : ℚ)*x+r ∧ (first : ℚ)*x+r<E.2 then w₀-3/2 else 0)+
    (if E.1≤((first : ℚ)+1)*x+r ∧ ((first : ℚ)+1)*x+r<E.2 then w₁-3/2 else 0)
  have hfirstTerm : (if c≤(first : ℚ)*x+r then φ first-3/2 else 0) =
      if δ≤r then φ₀-3/2 else 0 := by
    by_cases hh : c≤(first : ℚ)*x+r
    · rw [if_pos hh,if_pos (hfirst.mp hh),hφ₀ hh]
    · rw [if_neg hh,if_neg (fun h => hh (hfirst.mpr h))]
  rw [hfirstTerm,hφ₁,hφ₂]
  simp only [hE₀,hE₁,show (2 : ℚ)-3/2=1/2 by norm_num]
  by_cases he : ⌊2*armModeRankSuffix M/x⌋%2=0
  · simp only [he,ite_true] at ht₀ ht₁ ht₂ hE
    change E=(base+δ,base+δ+small) at hE
    have helo : lo=δ := by change E.1-base=δ; rw [hE]; dsimp only; ring
    have hehi : hi=δ+small := by change E.2-base=δ+small; rw [hE]; dsimp only; ring
    have hv := foldChargeVirtual_value D M u weight preferred hFold hp he I hI
    have hvterm : (if stop≤((N-1 : ℕ) : ℚ)*x+r then φ (N-1)-3/2 else 0) =
        if δ+small≤r then (1/2 : ℚ) else 0 := by
      have hciff : stop≤((N-1 : ℕ) : ℚ)*x+r ↔ δ+small≤r := by constructor <;> intro hh <;> linarith only [ht₀,hh]
      by_cases hh : stop≤((N-1 : ℕ) : ℚ)*x+r
      · have hhφ : φ (N-1)=2 := by
          simpa only [φ,Nat.cast_ofNat] using congrArg (fun v : ℕ => (v : ℚ)) (hv hh)
        rw [if_pos hh,if_pos (hciff.mp hh),hhφ]; norm_num
      · rw [if_neg hh,if_neg (fun h => hh (hciff.mpr h))]
    have hc₁ : (N : ℚ)*x+r<stop ↔ r<δ+small-x := by constructor <;> intro hh <;> linarith only [ht₁,hh]
    have hc₂ : ¬((N+1 : ℕ) : ℚ)*x+r<stop := by intro hh; linarith only [ht₂,hh,hδ₁,hs₁,hr₀]
    rw [hvterm,if_neg hc₂]
    simp only [hc₁,add_zero]
    simpa only [φ₀,φ₁,a,helo,hehi,Bool.false_eq_true,ite_false,ite_true,add_zero] using
      foldChargeLocal_price x δ small r w₀ w₁ false preferred hx hδ₀ hδ₁ hs₀ hs₁ hr₀ hr₁ hp
  · simp only [he,ite_false] at ht₀ ht₁ ht₂ hE
    change E=(base+δ+small,base+δ+x) at hE
    have helo : lo=δ+small := by change E.1-base=δ+small; rw [hE]; dsimp only; ring
    have hehi : hi=δ+x := by change E.2-base=δ+x; rw [hE]; dsimp only; ring
    have hc₀ : ¬stop≤((N-1 : ℕ) : ℚ)*x+r := by intro hh; linarith only [ht₀,hh,hδ₀,hs₀,hr₁]
    have hc₁ : (N : ℚ)*x+r<stop ↔ r<δ+small := by constructor <;> intro hh <;> linarith only [ht₁,hh]
    have hc₂ : ((N+1 : ℕ) : ℚ)*x+r<stop ↔ r<δ+small-x := by constructor <;> intro hh <;> linarith only [ht₂,hh]
    rw [if_neg hc₀]
    simp only [hc₁,hc₂,add_zero]
    simpa only [φ₀,φ₁,a,helo,hehi,Bool.true_eq,ite_false,ite_true,add_zero] using
      foldChargeLocal_price x δ small r w₀ w₁ true preferred hx hδ₀ hδ₁ hs₀ hs₁ hr₀ hr₁ hp


private theorem foldChargeWidth_split (l r t : ℚ) :
    max 0 (r-l) = max 0 (min r t-l)+max 0 (r-max l t) := by
  by_cases h : r≤l
  · have h₀ : min r t-l≤0 := by linarith only [min_le_left r t,h]
    have h₁ : r-max l t≤0 := by linarith only [le_max_left l t,h]
    rw [max_eq_left (sub_nonpos.mpr h),max_eq_left h₀,max_eq_left h₁]
    norm_num
  · by_cases ht : t≤l
    · have htr : t≤r := by linarith
      rw [min_eq_right htr,max_eq_left ht,max_eq_left (sub_nonpos.mpr ht),zero_add]
    · by_cases hrt : r≤t
      · have hlt : l≤t := by linarith
        rw [min_eq_left hrt,max_eq_right hlt,max_eq_left (sub_nonpos.mpr hrt),add_zero]
      · rw [min_eq_right ((lt_of_not_ge hrt).le),max_eq_right ((lt_of_not_ge ht).le),
          max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
        ring

private theorem foldChargeClip_split (I : ArmHigherResidueCell) (lo hi t : ℚ) :
    max 0 (min I.hi hi-max I.lo lo) =
      max 0 (min I.hi (min hi t)-max I.lo lo)+
      max 0 (min I.hi hi-max I.lo (max lo t)) := by
  simpa only [min_assoc,max_assoc] using foldChargeWidth_split (max I.lo lo) (min I.hi hi) t

private theorem foldChargeWeightedCell_clip (I : ArmHigherResidueCell) (lo hi t a b : ℚ)
    (hI : I.lo<I.hi) (hlo : lo≤I.lo ∨ I.hi≤lo) (hhi : hi≤I.lo ∨ I.hi≤hi)
    (hhalf : (t≤I.lo ∨ I.hi≤t) ∨ a=b) :
    (I.hi-I.lo)*(if lo≤armHigherCellMid I ∧ armHigherCellMid I<hi then
      (if armHigherCellMid I<t then a else b) else 0) =
      a*max 0 (min I.hi (min hi t)-max I.lo lo)+
      b*max 0 (min I.hi hi-max I.lo (max lo t)) := by
  rcases hhalf with ht | rfl
  · have hmin : min hi t≤I.lo ∨ I.hi≤min hi t := by
      by_cases hh : hi≤t
      · simpa only [min_eq_left hh] using hhi
      · simpa only [min_eq_right ((lt_of_not_ge hh).le)] using ht
    have hmax : max lo t≤I.lo ∨ I.hi≤max lo t := by
      by_cases hh : lo≤t
      · simpa only [max_eq_right hh] using ht
      · simpa only [max_eq_left ((lt_of_not_ge hh).le)] using hlo
    rw [←foldChargeCell_clip I lo (min hi t) hI hlo hmin,
      ←foldChargeCell_clip I (max lo t) hi hI hmax hhi]
    simp only [lt_min_iff,max_le_iff]
    by_cases hl : lo≤armHigherCellMid I <;> by_cases hh : armHigherCellMid I<hi <;>
      by_cases hm : armHigherCellMid I<t <;>
      simp [hl,hh,hm,show t≤armHigherCellMid I ↔ ¬armHigherCellMid I<t from ⟨not_lt_of_ge,le_of_not_gt⟩] <;> ring
  · rw [←mul_add,←foldChargeClip_split,←foldChargeCell_clip I lo hi hI hlo hhi]
    split_ifs <;> ring


private theorem foldChargeE_translated_no_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0<x) (hs : 0≤armModeRankSuffix M)
    (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) (j : ℤ) :
    let E := armFoldChargeInterval M x
    (E.1+(j : ℚ)*x≤I.lo ∨ I.hi≤E.1+(j : ℚ)*x) ∧
      (E.2+(j : ℚ)*x≤I.lo ∨ I.hi≤E.2+(j : ℚ)*x) := by
  let E := armFoldChargeInterval M x
  let c := 1+armModeRankMove M 1
  let stop := c+2*armModeRankSuffix M
  let tail := (armHigherFoldShape M x).alternatingPeriods
  have hc (k : ℤ) := foldChargeTranslated_no_cut D M u hx hI c
    (Or.inr (foldChargeEndpoint_cut D M x c (Or.inr (Or.inl rfl)))) k
  have hstop (k : ℤ) := foldChargeTranslated_no_cut D M u hx hI stop
    (Or.inr (foldChargeEndpoint_cut D M x stop (Or.inr (Or.inr rfl)))) k
  have ht := foldChargeInterval_tail_eq M hx hs
  change (E.1+(j : ℚ)*x≤I.lo ∨ I.hi≤E.1+(j : ℚ)*x) ∧
    (E.2+(j : ℚ)*x≤I.lo ∨ I.hi≤E.2+(j : ℚ)*x)
  by_cases he : ⌊2*armModeRankSuffix M/x⌋%2=0
  · have helo : E.1=c := by simp only [E,c,armFoldChargeInterval,he,ite_true,Prod.fst]
    have hehi : E.2=stop-(tail : ℚ)*x := by
      have hh : stop-(tail : ℚ)*x=E.2 := by simpa only [he,ite_true] using ht
      exact hh.symm
    rw [helo,hehi]
    refine ⟨hc j,?_⟩
    have hh : stop-(tail : ℚ)*x+(j : ℚ)*x=stop+((j-(tail : ℤ) : ℤ) : ℚ)*x := by push_cast; ring
    rw [hh]
    exact hstop (j-tail)
  · have hehi : E.2=c+x := by simp only [E,c,armFoldChargeInterval,he,ite_false,Prod.snd]
    have helo : E.1=stop-(tail : ℚ)*x-x := by
      have hh : stop-(tail : ℚ)*x=E.1+x := by simpa only [he,ite_false] using ht
      linarith only [hh]
    rw [helo,hehi]
    constructor
    · have hh : stop-(tail : ℚ)*x-x+(j : ℚ)*x=stop+((j-(tail : ℤ)-1 : ℤ) : ℚ)*x := by push_cast; ring
      rw [hh]
      exact hstop (j-tail-1)
    · have hh : c+x+(j : ℚ)*x=c+((j+1 : ℤ) : ℚ)*x := by push_cast; ring
      rw [hh]
      exact hc (j+1)


private theorem foldChargeClip_translate (lo hi l r base : ℚ) :
    max 0 (min hi r-max lo l)=
      max 0 (min (hi-base) (r-base)-max (lo-base) (l-base)) := by
  rw [min_sub_sub_right,max_sub_sub_right]
  congr 1
  ring

private theorem foldChargeMass_translate (M : TranslatedArmMode) (x : ℚ) (i : Fin 4) :
    let E := armFoldChargeInterval M x
    let base := (⌊(1+armModeRankMove M 1)/x⌋ : ℚ)*x
    let period := base+((i.val/2 : ℕ) : ℚ)*x
    armFoldChargeMass M x i = max 0
      (min (E.2-period) ((((i.val%2 : ℕ) : ℚ)+1)*x/2)-
        max (E.1-period) (((i.val%2 : ℕ) : ℚ)*x/2)) := by
  let base := (⌊(1+armModeRankMove M 1)/x⌋ : ℚ)*x
  let period := base+((i.val/2 : ℕ) : ℚ)*x
  have hl : base+(i.val : ℚ)*x/2-period=((i.val%2 : ℕ) : ℚ)*x/2 := by
    fin_cases i <;> dsimp [period] <;> norm_num <;> ring
  have hr : base+((i.val : ℚ)+1)*x/2-period=(((i.val%2 : ℕ) : ℚ)+1)*x/2 := by
    fin_cases i <;> dsimp [period] <;> norm_num <;> ring
  dsimp only
  unfold armFoldChargeMass
  dsimp only
  rw [foldChargeClip_translate _ _ _ _ period,hl,hr]

private theorem foldChargeWeighted_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (hx : 0<x) (lo hi a b : ℚ)
    (hclip : ∀ l r : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi r-max I.lo l))).sum=max 0 (min x r-max 0 l))
    (hgeom : ∀ I∈armHigherResidueCells D M u x,
      (lo≤I.lo ∨ I.hi≤lo) ∧ (hi≤I.lo ∨ I.hi≤hi) ∧
      ((x/2≤I.lo ∨ I.hi≤x/2) ∨ a=b)) :
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if lo≤armHigherCellMid I ∧ armHigherCellMid I<hi then
        (if armHigherCellMid I<x/2 then a else b) else 0))).sum =
      a*max 0 (min hi (x/2)-max lo 0)+b*max 0 (min hi x-max lo (x/2)) := by
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I =>
        a*max 0 (min I.hi (min hi (x/2))-max I.lo lo)+
        b*max 0 (min I.hi hi-max I.lo (max lo (x/2))))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro I hI
      obtain ⟨hl,hr,hh⟩ := hgeom I hI
      exact foldChargeWeightedCell_clip I lo hi (x/2) a b
        (armHigherResidueCells_bounds D M u hx hI).2.1 hl hr hh
    _ = a*max 0 (min x (min hi (x/2))-max 0 lo)+
        b*max 0 (min x hi-max 0 (max lo (x/2))) := by
      rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left,hclip,hclip]
    _ = _ := by
      have hh : min hi (x/2)≤x := (min_le_right _ _).trans (by linarith only [hx])
      have hl : 0≤max lo (x/2) := (by linarith only [hx] : (0 : ℚ)≤x/2).trans (le_max_right _ _)
      rw [min_eq_right hh,max_eq_right hl,min_comm x hi,max_comm 0 lo]


private theorem foldChargeE_period_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (d : Fin 2)
    (hx : 0<x) (hs : 0≤armModeRankSuffix M)
    (hclip : ∀ l r : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi r-max I.lo l))).sum=max 0 (min x r-max 0 l))
    (hhalf : armHigherResidue x (x/2)∈armHigherResidueCuts D M x ∨
      ∀ e : Fin 2, weight ⟨2*e.val,by omega⟩=weight ⟨2*e.val+1,by omega⟩) :
    let E := armFoldChargeInterval M x
    let period := (⌊(1+armModeRankMove M 1)/x⌋ : ℚ)*x+(d.val : ℚ)*x
    let index := fun I : ArmHigherResidueCell =>
      (⟨(2*d.val+(if armHigherCellMid I<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if E.1≤period+armHigherCellMid I ∧ period+armHigherCellMid I<E.2 then
        (weight (index I) : ℚ)-3/2 else 0))).sum =
      ((weight ⟨2*d.val,by omega⟩ : ℚ)-3/2)*armFoldChargeMass M x ⟨2*d.val,by omega⟩+
      ((weight ⟨2*d.val+1,by omega⟩ : ℚ)-3/2)*armFoldChargeMass M x ⟨2*d.val+1,by omega⟩ := by
  let E := armFoldChargeInterval M x
  let period := (⌊(1+armModeRankMove M 1)/x⌋ : ℚ)*x+(d.val : ℚ)*x
  let lo := E.1-period
  let hi := E.2-period
  let i₀ : Fin 4 := ⟨2*d.val,by omega⟩
  let i₁ : Fin 4 := ⟨2*d.val+1,by omega⟩
  let a : ℚ := (weight i₀ : ℚ)-3/2
  let b : ℚ := (weight i₁ : ℚ)-3/2
  let index := fun I : ArmHigherResidueCell =>
    (⟨(2*d.val+(if armHigherCellMid I<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
  have hgeom (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
      (lo≤I.lo ∨ I.hi≤lo) ∧ (hi≤I.lo ∨ I.hi≤hi) ∧
        ((x/2≤I.lo ∨ I.hi≤x/2) ∨ a=b) := by
    have hc := foldChargeE_translated_no_cut D M u hx hs I hI
      (-(⌊(1+armModeRankMove M 1)/x⌋+(d.val : ℤ)))
    have hshift : ((-(⌊(1+armModeRankMove M 1)/x⌋+(d.val : ℤ)) : ℤ) : ℚ)*x = -period := by
      dsimp [period]; push_cast; ring
    dsimp only at hc
    rw [hshift] at hc
    have helo : E.1+-period=lo := by dsimp [lo]; ring
    have hehi : E.2+-period=hi := by dsimp [hi]; ring
    rw [helo,hehi] at hc
    refine ⟨hc.1,hc.2,?_⟩
    rcases hhalf with hh | hh
    · have hres : armHigherResidue x (x/2)=x/2 := armHigherResidue_eq_self hx (by linarith only [hx]) (by linarith only [hx])
      rw [hres] at hh
      exact Or.inl (armHigherResidueCells_no_cut D M u hx hI hh)
    · apply Or.inr
      have hw := congrArg (fun v : ℕ => (v : ℚ)) (hh d)
      dsimp [a,b,i₀,i₁]
      linarith only [hw]
  have hdiv₀ : (2*d.val)/2=d.val := by omega
  have hdiv₁ : (2*d.val+1)/2=d.val := by omega
  have hmod₀ : (2*d.val)%2=0 := by omega
  have hmod₁ : (2*d.val+1)%2=1 := by omega
  have hm₀ := foldChargeMass_translate M x i₀
  have hm₁ := foldChargeMass_translate M x i₁
  dsimp only [i₀,i₁] at hm₀ hm₁
  norm_num only [hdiv₀,hdiv₁,hmod₀,hmod₁,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,zero_mul] at hm₀ hm₁
  have htwo : (2 : ℚ)*x/2=x := by ring
  rw [htwo] at hm₁
  have hint := foldChargeWeighted_integral D M u hx lo hi a b hclip hgeom
  dsimp only
  change ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      (if E.1≤period+armHigherCellMid I ∧ period+armHigherCellMid I<E.2 then
        (weight (index I) : ℚ)-3/2 else 0))).sum = a*armFoldChargeMass M x i₀+b*armFoldChargeMass M x i₁
  rw [hm₀,hm₁]
  calc
    _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
        (if lo≤armHigherCellMid I ∧ armHigherCellMid I<hi then
          (if armHigherCellMid I<x/2 then a else b) else 0))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro I _
      have he : (E.1≤period+armHigherCellMid I ∧ period+armHigherCellMid I<E.2) ↔
          lo≤armHigherCellMid I ∧ armHigherCellMid I<hi := by
        dsimp [lo,hi]; constructor <;> intro hh <;> constructor <;> linarith only [hh.1,hh.2]
      by_cases hh : E.1≤period+armHigherCellMid I ∧ period+armHigherCellMid I<E.2
      · rw [if_pos hh,if_pos (he.mp hh)]
        by_cases hm : armHigherCellMid I<x/2
        · have hidx : index I=i₀ := by apply Fin.ext; dsimp only [index,i₀]; simp only [hm,ite_true,add_zero]; omega
          rw [if_pos hm,hidx]
        · have hidx : index I=i₁ := by apply Fin.ext; dsimp only [index,i₁]; simp only [hm,ite_false]; omega
          rw [if_neg hm,hidx]
      · rw [if_neg hh,if_neg (fun h => hh (he.mpr h))]
    _ = _ := hint


private theorem foldChargeE_integral (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ)
    (hx : 0<x) (hg : 0≤armModeRankMove M 1) (hs : 0≤armModeRankSuffix M)
    (hclip : ∀ l r : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi r-max I.lo l))).sum=max 0 (min x r-max 0 l))
    (hhalf : armHigherResidue x (x/2)∈armHigherResidueCuts D M x ∨
      ∀ e : Fin 2, weight ⟨2*e.val,by omega⟩=weight ⟨2*e.val+1,by omega⟩) :
    let first := ⌊(1+armModeRankMove M 1)/x⌋₊
    let E := armFoldChargeInterval M x
    let index := fun (d : ℕ) (I : ArmHigherResidueCell) =>
      (⟨(2*d+(if armHigherCellMid I<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      ((if E.1≤(first : ℚ)*x+armHigherCellMid I ∧ (first : ℚ)*x+armHigherCellMid I<E.2 then
        (weight (index 0 I) : ℚ)-3/2 else 0)+
      (if E.1≤((first : ℚ)+1)*x+armHigherCellMid I ∧ ((first : ℚ)+1)*x+armHigherCellMid I<E.2 then
        (weight (index 1 I) : ℚ)-3/2 else 0)))).sum =
      ∑ i : Fin 4, ((weight i : ℚ)-3/2)*armFoldChargeMass M x i := by
  obtain ⟨_,_,_,_,hbase,_⟩ := foldChargeCoordinates M hx hg
  have h₀ := foldChargeE_period_integral D M u weight ⟨0,by decide⟩ hx hs hclip hhalf
  have h₁ := foldChargeE_period_integral D M u weight ⟨1,by decide⟩ hx hs hclip hhalf
  dsimp only at h₀ h₁ ⊢
  norm_num only [hbase,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,mul_zero,mul_one,add_zero,zero_add] at h₀ h₁ ⊢
  have hshift : (⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)*x+x=
      ((⌊(1+armModeRankMove M 1)/x⌋₊ : ℚ)+1)*x := by ring
  rw [hshift] at h₁
  simp only [mul_add,List.sum_map_add]
  rw [h₀,h₁]
  simp only [Fin.sum_univ_succ]
  norm_num
  ring


private theorem foldChargePotentials_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) {x : ℚ} (weight : Fin 4 → ℕ) (preferred : ℕ)
    (hFold : armHigherFoldGuard D M u x) (hp : preferred≤1)
    (hclip : ∀ l r : ℚ, ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi r-max I.lo l))).sum=max 0 (min x r-max 0 l))
    (hhalf : armHigherResidue x (x/2)∈armHigherResidueCuts D M x ∨
      ∀ e : Fin 2, weight ⟨2*e.val,by omega⟩=weight ⟨2*e.val+1,by omega⟩) :
    let potentials := armFoldChargePotentials D M u x weight (armFoldChargeAnchor M x preferred)
    armHigherPivotCharge D M u x (armHigherFoldShape M x) potentials.1 potentials.2 =
      armFoldChargeLine M x weight := by
  let Q := armHigherFoldShape M x
  let first := ⌊(1+armModeRankMove M 1)/x⌋₊
  let number := max (⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1)
    (Q.principalPeriods+Q.alternatingPeriods)
  let anchor := armFoldChargeAnchor M x preferred
  let φ := fun (I : ArmHigherResidueCell) (j : ℕ) => (armFoldChargePotential M x weight anchor ⟨I,false,j,false⟩ : ℚ)
  let P := fun I : ArmHigherResidueCell => ((List.range number).map
    (fun j : ℕ => if (j : ℚ)*x+armHigherCellMid I<armModeRankMove M 1 then (3 : ℚ) else 0)).sum
  let E := armFoldChargeInterval M x
  let index := fun (d : ℕ) (I : ArmHigherResidueCell) =>
    (⟨(2*d+(if armHigherCellMid I<x/2 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
  let F := fun I : ArmHigherResidueCell =>
    (if E.1≤(first : ℚ)*x+armHigherCellMid I ∧ (first : ℚ)*x+armHigherCellMid I<E.2 then
      (weight (index 0 I) : ℚ)-3/2 else 0)+
    (if E.1≤((first : ℚ)+1)*x+armHigherCellMid I ∧ ((first : ℚ)+1)*x+armHigherCellMid I<E.2 then
      (weight (index 1 I) : ℚ)-3/2 else 0)
  have hM := hFold.1.2.1
  have hx : 0<x := hFold.1.2.2.1
  have hg := armModeRankMove_nonneg M hM 1
  have hs := (armModeRankSuffix_pos M hM).le
  obtain ⟨_,_,hstop,_⟩ := foldChargeRange_bounds M hx hg hs
  have hgn : armModeRankMove M 1≤(number : ℚ)*x := by
    change 1+armModeRankMove M 1+2*armModeRankSuffix M<(number : ℚ)*x at hstop
    linarith only [hstop,hs]
  have hcell (I : ArmHigherResidueCell) (hI : I∈armHigherResidueCells D M u x) :
      ((List.range number).map (fun j : ℕ => (foldChargeRowFactor M x Q I j : ℚ)*(φ I j-3/2))).sum = P I+F I := by
    rw [foldChargePeriod_cost D M u weight preferred hFold I hI,foldChargeFirst_eq M x]
    exact congrArg (fun y : ℚ => P I+y) (foldChargeBoundary_price D M u weight preferred hFold hp I hI)
  have htotal : ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*
      ((List.range number).map (fun j : ℕ => (foldChargeRowFactor M x Q I j : ℚ)*(φ I j-3/2))).sum)).sum =
      3*armModeRankMove M 1+∑ i : Fin 4, ((weight i : ℚ)-3/2)*armFoldChargeMass M x i := by
    calc
      _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*(P I+F I))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro I hI
        rw [hcell I hI]
      _ = ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*P I)).sum+
          ((armHigherResidueCells D M u x).map (fun I => (I.hi-I.lo)*F I)).sum := by
        simp only [mul_add,List.sum_map_add]
      _ = _ := by
        rw [foldChargePrefix_integral D M u number hx hg hgn hclip,
          foldChargeE_integral D M u weight hx hg hs hclip hhalf]
  have hcenter : (∑ i : Fin 4, ((weight i : ℚ)-3/2)*armFoldChargeMass M x i) =
      (∑ i : Fin 4, (weight i : ℚ)*armFoldChargeMass M x i)-
        (3/2)*((armFoldChargeInterval M x).2-(armFoldChargeInterval M x).1) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,foldChargeMass_sum M hx]
  dsimp only
  calc
    _ = max 0 (3*(1+armModeRankSuffix M)+(3*armModeRankMove M 1+
        ∑ i : Fin 4, ((weight i : ℚ)-3/2)*armFoldChargeMass M x i)) := by
      rw [foldChargeCentered_period_value D M u x weight anchor hFold.2.1,htotal]
    _ = max 0 (armFoldChargeLine M x weight) := by
      rw [hcenter]
      unfold armFoldChargeLine
      congr 1
      ring
    _ = armFoldChargeLine M x weight := max_eq_right (foldChargeLine_pos D M u hFold weight).le


/-- The explicit folded source potentials realize the A1 fold charge.
The choice is among the two unit forms or the five half-arm forms. -/
theorem armHigherFold_charge (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hD : D.Covers)
    (hFold : armHigherFoldGuard D M u x)
    (hAdmit : armHigherPivotAdmitted D M u x (armHigherFoldShape M x)) :
    ∃ ur uc : List ℕ,
      armHigherFeasible D M u x (armHigherFoldShape M x) ur uc ∧
      armHigherPivotCharge D M u x (armHigherFoldShape M x) ur uc ≤ -armHigherFold D M u x := by
  have hx : 0<x := hFold.1.2.2.1
  have hclip (l r : ℚ) : ((armHigherResidueCells D M u x).map
      (fun I => max 0 (min I.hi r-max I.lo l))).sum=max 0 (min x r-max 0 l) := by
    simpa only [armHigherClipWidth] using armHigherResidueCells_clip_sum D M u x l r hx
  cases hHalf : D.shifts.contains (1/2) with
  | false =>
    obtain ⟨q,hq⟩ := foldCharge_unit_attains D M u x hHalf
    let potentials := armFoldChargePotentials D M u x (armHigherFoldUnitWeight q)
      (armFoldChargeAnchor M x (1-q.val))
    refine ⟨potentials.1,potentials.2,foldChargeUnit_feasible D M u q hFold hAdmit hHalf,?_⟩
    apply le_of_eq
    have hhalf : armHigherResidue x (x/2)∈armHigherResidueCuts D M x ∨
        ∀ e : Fin 2, armHigherFoldUnitWeight q ⟨2*e.val,by omega⟩=
          armHigherFoldUnitWeight q ⟨2*e.val+1,by omega⟩ := by
      apply Or.inr
      intro e
      fin_cases q <;> fin_cases e <;> decide
    exact (foldChargePotentials_cost D M u (armHigherFoldUnitWeight q) (1-q.val)
      hFold (foldChargeUnit_props q).1 hclip hhalf).trans hq
  | true =>
    obtain ⟨q,hq⟩ := foldCharge_mixed_attains D M u x hHalf
    let potentials := armFoldChargePotentials D M u x (armHigherFoldMixedWeight q)
      (armFoldChargeAnchor M x (armHigherFoldMixedAnchor q))
    refine ⟨potentials.1,potentials.2,foldChargeMixed_feasible D M u q hFold hAdmit hHalf,?_⟩
    apply le_of_eq
    have hMove : armModeRankMove M (1/2)=armModeRankMove M 1 :=
      hFold.2.2.2.2.resolve_left (fun hh => hh (List.contains_iff_mem.mp hHalf))
    exact (foldChargePotentials_cost D M u (armHigherFoldMixedWeight q) (armHigherFoldMixedAnchor q)
      hFold (foldChargeMixed_props q).1 hclip (Or.inl (foldChargeHalf_cut D M x hHalf hMove))).trans hq

private theorem foldChargeConstantCost (ts : List ArmHigherResidualType) (h : ℚ) :
    (ts.zipWith (fun (t : ArmHigherResidualType) (v : ℚ) => armHigherTypeMass t * v)
      (List.replicate ts.length h)).sum = h * (ts.map armHigherTypeMass).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.sum_cons, List.map_cons, ih]
    ring

/-- A fixed full-row/zero-column potential gives the entry price for any shape.
This is an arithmetic fallback, without an admission or pivot-list condition. -/
private theorem foldChargeFullRow_feasible (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) :
    let ts := armHigherPivotTypes D M u x Q
    let h := armHigherOrder D + 1
    armHigherFeasible D M u x Q (List.replicate ts.1.length h)
      (List.replicate ts.2.length 0) := by
  classical
  dsimp only
  unfold armHigherFeasible
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · intro v hv
    have he := (List.mem_replicate.mp hv).2
    omega
  · intro v hv
    have he := (List.mem_replicate.mp hv).2
    omega
  · intro i j
    rw [List.getD_replicate _ i.isLt, List.getD_replicate _ j.isLt, Nat.add_zero]
    dsimp only [armHigherPivotWeight]
    exact Nat.sub_le _ _

private theorem foldChargeFullRow_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) :
    let ts := armHigherPivotTypes D M u x Q
    let h := armHigherOrder D + 1
    armHigherPivotCharge D M u x Q (List.replicate ts.1.length h)
      (List.replicate ts.2.length 0) =
      max 0 (((armHigherOrder D : ℚ) + 1) * (1 + armModeRankSuffix M)) := by
  dsimp only
  unfold armHigherPivotCharge
  dsimp only
  simp only [bind_pure_comp, List.map_eq_map, List.map_replicate]
  rw [foldChargeConstantCost, foldChargeConstantCost]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem foldCharge_entry_case (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape)
    (hBound : max 0 (((armHigherOrder D : ℚ) + 1) * (1 + armModeRankSuffix M)) ≤
      -armHigherFold D M u x) :
    ∃ ur uc : List ℕ, armHigherFeasible D M u x Q ur uc ∧
      armHigherPivotCharge D M u x Q ur uc ≤ -armHigherFold D M u x := by
  let ts := armHigherPivotTypes D M u x Q
  let h := armHigherOrder D + 1
  refine ⟨List.replicate ts.1.length h, List.replicate ts.2.length 0,
    foldChargeFullRow_feasible D M u x Q, ?_⟩
  exact (foldChargeFullRow_value D M u x Q).le.trans hBound

#print axioms armHigherFold_charge
#print axioms foldChargePotentials_cost
#print axioms foldChargeE_integral
#print axioms foldChargeBoundary_price
#print axioms foldChargeUnit_feasible
#print axioms foldChargeMixed_feasible
#print axioms foldChargePotential_edge
#print axioms foldChargeAnchor_other
#print axioms foldChargeWeight_E_pair
#print axioms foldChargeType_E_no_common
#print axioms foldChargeLocal_price
#print axioms foldChargeType_nonprefix
#print axioms foldChargeType_inE
#print axioms foldChargePhysical_node
#print axioms foldChargeType_pair_role
#print axioms foldChargeType_localPeriod
#print axioms foldChargeAnchor_bounds
#print axioms foldChargeTiles_sum
#print axioms foldChargeCell_clip
#print axioms foldChargeTranslated_no_cut
#print axioms foldChargeHalf_cut
#print axioms foldChargeCentered_value
#print axioms foldChargeCentered_side
#print axioms foldChargeResidual_localPeriod
#print axioms foldChargeIndex_of_mem
#print axioms foldChargeInterval_tail_bounds
#print axioms foldChargeFirst_eq
#print axioms foldChargeTypes_member
#print axioms foldChargeIndex_spec
#print axioms foldChargePotential_eq
#print axioms foldChargeResidualAt_nonprefix
#print axioms foldChargeMass_partition
#print axioms foldChargeResidualAt_cases
#print axioms foldChargePeriod_lt
#print axioms foldChargePeriods_mem
#print axioms foldChargeShape_bounds
#print axioms foldChargeTypes_side_sum
#print axioms foldChargeResidualAt_flip
#print axioms foldChargeProject_leading_congr
#print axioms foldChargePrefix_sameHalf
#print axioms foldChargePeriods_flip
#print axioms foldChargeEntry_symm
#print axioms foldChargeProject_congr
#print axioms foldChargePrefix_unit_all
#print axioms foldChargePrefix_leading
#print axioms foldChargeFloor_half
#print axioms foldCharge_mixed_attains
#print axioms foldChargePotentials_value
#print axioms foldCharge_unit_min
#print axioms foldCharge_mixed_min
#print axioms foldCharge_unit_attains
#print axioms foldChargeMass_sum
#print axioms foldCharge_formula
#print axioms foldChargeWeight_sameDigits
#print axioms foldChargeInterval_bounds
#print axioms foldChargeLine_pos
#print axioms foldChargeOverlap_cumulative
#print axioms foldChargeFullRow_feasible
#print axioms foldChargeFullRow_value
#print axioms foldCharge_entry_case

end CatalanCore.Uniform.Content.Generic.UR
