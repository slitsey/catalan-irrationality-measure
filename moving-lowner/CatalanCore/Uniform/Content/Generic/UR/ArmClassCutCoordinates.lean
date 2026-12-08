module

public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaFloorSound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- The labels in the arm source array are exactly their positions.
The two node endpoints occupy 0 and 1 before the translated heads. -/
theorem armClass_cutLabels (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    let cuts := (lownerArmClass D M u).cuts
    cuts.map LownerCutSource.label = List.range cuts.length := by
  dsimp only
  simp only [LownerArmClass.cuts, lownerArmClass, List.map_cons, List.map_map, List.length_cons,
    List.length_map, List.length_zipIdx]
  have h : D.shifts.zipIdx.map (fun (_, i) => i + 2) = List.range' 2 D.shifts.length := by
    have he : D.shifts.zipIdx.map (fun (_, i) => i + 2) =
        D.shifts.zipIdx.map ((· + 2) ∘ Prod.snd) := by
      apply List.map_congr_left
      rintro ⟨_, _⟩ _
      rfl
    rw [he, ← List.map_map, List.zipIdx_map_snd, ← List.range_eq_range', List.range'_eq_map_range]
    apply List.map_congr_left
    intro i _
    omega
  change 0 :: 1 :: D.shifts.zipIdx.map (fun (_, i) => i + 2) =
    List.range (D.shifts.length + 1 + 1)
  rw [h, List.range_eq_range']
  rfl

/-- Every source is found at its own label. -/
theorem armClass_cut_get (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (s : LownerCutSource) (hs : s ∈ (lownerArmClass D M u).cuts) :
    (lownerArmClass D M u).cuts[s.label]? = some s := by
  let cuts := (lownerArmClass D M u).cuts
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hs
  have hl := congrArg (fun (xs : List ℕ) => xs[i]?) (armClass_cutLabels D M u)
  have hh : cuts[i]? = some s := by
    rw [List.getElem?_eq_getElem hi, he]
  have hIndex : s.label = i := by
    change (cuts.map LownerCutSource.label)[i]? = (List.range cuts.length)[i]? at hl
    have hRange : (List.range cuts.length)[i]? = some i := by
      rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]
    rw [List.getElem?_map, hh, hRange] at hl
    exact Option.some.inj hl
  rwa [hIndex]

/-- In the exact floor list the reciprocal value for a cut is stored at
its own label. -/
theorem armClass_cutFloor (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (s : LownerCutSource) (hs : s ∈ (lownerArmClass D M u).cuts) (x : ℚ) :
    ((lownerArmClass D M u).cuts.map (fun s => ⌊s.slope + s.intercept / x⌋))[s.label]? =
      some ⌊s.slope + s.intercept / x⌋ := by
  rw [List.getElem?_map, armClass_cut_get D M u s hs]
  rfl

/-- The scaled folded form is the fractional coordinate of the rational
reciprocal floor, with the same sign convention for translated heads. -/
theorem armCut_eval_fraction (s : LownerCutSource) (x : ℚ) (hx : 0 < x) :
    let q := s.slope + s.intercept / x
    (s.cut ⌊q⌋).eval x = (q - (⌊q⌋ : ℤ)) * x := by
  dsimp only
  simp only [LownerCutSource.cut, Form.eval, add_sub_assoc, add_mul]
  field_simp [hx.ne']
  <;> ring

/-- Every head of a translated class comes from its actual shift, with the
native move and reduced phase. -/
theorem armClass_head_data (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (h : LownerArmHead) (hh : h ∈ (lownerArmClass D M u).heads) :
    h.shift ∈ D.shifts ∧ h.phase = (lownerLambdaPoleIndex h.shift u : ℚ) / h.shift.den ∧
      h.move = armModeRankMove M h.shift := by
  rw [lownerArmClass] at hh
  obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hh
  have hs : s ∈ D.shifts.zipIdx.map Prod.fst := List.mem_map.mpr ⟨(s, i), hi, rfl⟩
  exact ⟨by simpa only [List.zipIdx_map_fst] using hs, rfl, rfl⟩

private theorem armClass_lower_fold (xs : List LownerArmHead) (a : ℚ) (h : LownerArmHead)
    (hh : h ∈ xs) :
    (h.shift.den : ℚ) * h.move ≤
      xs.foldl (fun z t => max z ((t.shift.den : ℚ) * t.move)) a := by
  have hBase (xs : List LownerArmHead) (a : ℚ) :
      a ≤ xs.foldl (fun z t => max z ((t.shift.den : ℚ) * t.move)) a := by
    induction xs generalizing a with
    | nil => rfl
    | cons s xs ih => exact (le_max_left _ _).trans (ih _)
  induction xs generalizing a with
  | nil => simp at hh
  | cons s xs ih =>
    rcases List.mem_cons.mp hh with rfl | hh'
    · exact (le_max_right _ _).trans (hBase xs _)
    · exact ih _ hh'

/-- The common period cap covers even the unshifted coordinates used to
read the translated head prefixes throughout the open body. -/
theorem armClass_head_periodCap (a : LownerArmClass) (h : LownerArmHead)
    (hh : h ∈ a.heads) (x y : ℚ) (hLo : 0 < a.lowerEnd) (hx : a.lowerEnd < x)
    (hMove : 0 ≤ h.move) (hUpper₀ : 0 ≤ a.upper) (hy : y < a.upper / x) :
    y + h.move / x < a.periods := by
  have hx₀ := hLo.trans hx
  have hden : (1 : ℚ) ≤ h.shift.den := by exact_mod_cast h.shift.den_pos
  have hM : h.move < x := (le_mul_of_one_le_left hMove hden).trans_lt
    ((armClass_lower_fold a.heads a.sigma h hh).trans_lt hx)
  have hMove' : h.move / x < 1 := (div_lt_one hx₀).mpr hM
  have hUpper : a.upper / x ≤ a.upper / a.lowerEnd :=
    div_le_div_of_nonneg_left hUpper₀ hLo hx.le
  have hFloor := Nat.lt_floor_add_one (a.upper / a.lowerEnd)
  unfold LownerArmClass.periods
  push_cast
  linarith only [hy, hUpper, hMove', hFloor]

#print axioms armClass_cutLabels
#print axioms armClass_cut_get
#print axioms armClass_cutFloor
#print axioms armCut_eval_fraction
#print axioms armClass_head_periodCap

end CatalanCore.Uniform.Content.Generic.UR
