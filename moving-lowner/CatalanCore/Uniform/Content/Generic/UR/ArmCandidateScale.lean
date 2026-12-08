module

public import CatalanCore.Uniform.Content.Generic.UR.ArmMomentScale
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

def armScaleSide (c : ℚ) (s : LownerArmSide) : LownerArmSide :=
  ⟨s.moments.map (armScaleMoment c), s.early⟩

def armScaleWindowCount (c : ℚ) (s : LownerArmWindowCount) : LownerArmWindowCount :=
  ⟨s.weight, armScaleSide c s.columns, armScaleSide c s.rows, s.paired⟩

private theorem armScaleMoment_test (c : ℚ) (hc : c ≠ 0) (z : ℚ) (m : ℚ × ℚ) :
    ((armScaleMoment c m).2 == (c * z) * (armScaleMoment c m).1) = (m.2 == z * m.1) := by
  simp only [armScaleMoment, mul_assoc]
  by_cases h : m.2 = z * m.1
  · simp [h]
  · have h' : c * m.2 ≠ c * (z * m.1) := fun hh => h (mul_left_cancel₀ hc hh)
    simp [h, h']

private theorem armScaleHeld (c : ℚ) (hc : c ≠ 0) (s : LownerArmSide) (z : ℚ) :
    (armScaleSide c s).held (c * z) = s.held z := by
  have h : ((fun m : ℚ × ℚ => m.2 != (c * z) * m.1) ∘ armScaleMoment c) =
      (fun m : ℚ × ℚ => m.2 != z * m.1) :=
    funext fun m => congrArg Bool.not (armScaleMoment_test c hc z m)
  simp only [LownerArmSide.held, armScaleSide, List.length_map, List.any_map, h]

private theorem armScaleLevel (c : ℚ) (hc : c ≠ 0) (s : LownerArmSide) :
    (armScaleSide c s).level = s.level.map (c * ·) := by
  have hAll (z : ℚ) :
      (s.moments.map (armScaleMoment c)).all (fun (a, b) => b == (c * z) * a) =
        s.moments.all (fun (a, b) => b == z * a) := by
    rw [List.all_map]
    congr 1
    funext m
    rcases m with ⟨a, b⟩
    exact armScaleMoment_test c hc z (a, b)
  unfold LownerArmSide.level
  simp only [armScaleSide, List.find?_map]
  have hx : (fun m : ℚ × ℚ => m.1 != 0) ∘ armScaleMoment c = (fun m => m.1 != 0) := rfl
  change (((s.moments.find? ((fun m : ℚ × ℚ => m.1 != 0) ∘ armScaleMoment c)).map
    (armScaleMoment c)).bind _) = _
  rw [hx]
  cases h : s.moments.find? (fun m : ℚ × ℚ => m.1 != 0) with
  | none => rfl
  | some m =>
    rcases m with ⟨a, b⟩
    change (if (s.moments.map (armScaleMoment c)).all
        (fun (u, v) => v == (c * b / a) * u) then some (c * b / a) else none) =
      (if s.moments.all (fun (u, v) => v == (b / a) * u) then some (b / a) else none).map (c * ·)
    rw [mul_div_assoc, hAll]
    split <;> rfl

private theorem armScaleRestricted (c : ℚ) (hc : c ≠ 0) (s : LownerArmWindowCount) (z : ℚ) :
    (armScaleWindowCount c s).restricted (c * z) = s.restricted z := by
  simp only [LownerArmWindowCount.restricted, armScaleWindowCount]
  rw [armScaleHeld c hc s.columns z, armScaleHeld c hc s.rows z]
  simp only [armScaleSide, mul_eq_zero, or_iff_right hc]

private theorem armScaleMoment_fst (c : ℚ) (hc : c ≠ 0) (m : ℚ × ℚ) :
    ((armScaleMoment c m).1 != 0) = (m.1 != 0) := by
  by_cases h : m.1 = 0 <;> simp [armScaleMoment, h]

private theorem armScaleMoment_snd (c : ℚ) (hc : c ≠ 0) (m : ℚ × ℚ) :
    ((armScaleMoment c m).2 != 0) = (m.2 != 0) := by
  by_cases h : m.2 = 0
  · simp [armScaleMoment, h]
  · have h' : c * m.2 ≠ 0 := mul_ne_zero hc h
    have e1 : (c * m.2 != 0) = true := bne_iff_ne.mpr h'
    have e2 : (m.2 != 0) = true := bne_iff_ne.mpr h
    show (c * m.2 != 0) = (m.2 != 0)
    rw [e1, e2]

/-- Scaling by a nonzero c preserves vanishing mass and nonzero moment on a side. -/
private theorem armScaleLevelInf (c : ℚ) (hc : c ≠ 0) (s : LownerArmSide) :
    (armScaleSide c s).levelInf = s.levelInf := by
  have h1 : ((fun m : ℚ × ℚ => m.1 == 0) ∘ armScaleMoment c) = (fun m => m.1 == 0) := by
    funext m
    simp [armScaleMoment]
  have h2 : ((fun m : ℚ × ℚ => m.2 != 0) ∘ armScaleMoment c) = (fun m => m.2 != 0) :=
    funext (armScaleMoment_snd c hc)
  simp only [LownerArmSide.levelInf, armScaleSide, List.all_map, List.any_map, h1, h2]

private theorem armScaleHeldInf (c : ℚ) (hc : c ≠ 0) (s : LownerArmSide) :
    (armScaleSide c s).heldInf = s.heldInf := by
  have h : ((fun m : ℚ × ℚ => m.1 != 0) ∘ armScaleMoment c) = (fun m => m.1 != 0) :=
    funext (armScaleMoment_fst c hc)
  simp only [LownerArmSide.heldInf, armScaleSide, List.length_map, List.any_map, h]

private theorem armScaleRestrictedInf (c : ℚ) (hc : c ≠ 0) (s : LownerArmWindowCount) :
    (armScaleWindowCount c s).restrictedInf = s.restrictedInf := by
  simp only [LownerArmWindowCount.restrictedInf, armScaleWindowCount]
  rw [armScaleHeldInf c hc, armScaleHeldInf c hc]
  rfl

private theorem armScaleWeighted (c : ℚ) (debit : ℚ) (cs : List LownerArmWindowCount)
    (f g : LownerArmWindowCount → ℕ)
    (h : ∀ t ∈ cs, g (armScaleWindowCount c t) = f t) :
    lownerArmWeighted debit (cs.map (armScaleWindowCount c)) g = lownerArmWeighted debit cs f := by
  unfold lownerArmWeighted
  generalize (⟨debit, 0⟩ : Form) = init
  induction cs generalizing init with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.map_cons, List.foldl_cons, h a List.mem_cons_self]
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) _

private theorem armScaleEraseDups (c : ℚ) (hc : c ≠ 0) (xs : List ℚ) :
    (xs.map (c * ·)).eraseDups = xs.eraseDups.map (c * ·) := by
  have h (a b : ℚ) : (c * a == c * b) = (a == b) := by
    by_cases he : a = b
    · simp [he]
    · have hn : c * a ≠ c * b := fun hh => he (mul_left_cancel₀ hc hh)
      simp [he, hn]
  have hLoop (xs acc : List ℚ) :
      List.eraseDupsBy.loop (· == ·) (xs.map (c * ·)) (acc.map (c * ·)) =
        (List.eraseDupsBy.loop (· == ·) xs acc).map (c * ·) := by
    induction xs generalizing acc with
    | nil => simp [List.eraseDupsBy.loop, List.map_reverse]
    | cons a xs ih =>
      simp only [List.map_cons, List.eraseDupsBy.loop, List.any_map]
      have he : ((fun b : ℚ => c * a == b) ∘ (c * ·)) = (fun b => a == b) :=
        funext (h a)
      rw [he]
      cases hb : acc.any (a == ·)
      · exact ih (a :: acc)
      · exact ih acc
  exact hLoop xs []

private theorem armScaleLevelList (c : ℚ) (hc : c ≠ 0) (cs : List LownerArmWindowCount) :
    (0 :: (cs.map (armScaleWindowCount c)).flatMap fun s =>
      s.columns.level.toList ++ s.rows.level.toList).eraseDups =
    ((0 :: cs.flatMap fun s => s.columns.level.toList ++ s.rows.level.toList).eraseDups).map (c * ·) := by
  rw [← armScaleEraseDups c hc]
  apply congrArg List.eraseDups
  have H : (cs.map (armScaleWindowCount c)).flatMap
      (fun s => s.columns.level.toList ++ s.rows.level.toList) =
      (cs.flatMap fun s => s.columns.level.toList ++ s.rows.level.toList).map (c * ·) := by
    induction cs with
    | nil => rfl
    | cons s cs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ih, armScaleWindowCount,
        armScaleLevel c hc]
      cases s.columns.level <;> cases s.rows.level <;> rfl
  simp [H]

/-- Changing the units of the leading moment preserves the entire exact candidate
list in order, including the first candidate and the distinguished level zero. -/
theorem armCandidateForms_scale (c : ℚ) (hc : c ≠ 0) (debit : ℚ)
    (cs : List LownerArmWindowCount) :
    lownerArmCandidateForms debit (cs.map (armScaleWindowCount c)) =
      lownerArmCandidateForms debit cs := by
  unfold lownerArmCandidateForms
  dsimp only
  have hf := armScaleWeighted c debit cs
    (fun s => s.columns.moments.length + s.rows.moments.length)
    (fun s => s.columns.moments.length + s.rows.moments.length)
    (fun s _ => by simp [armScaleWindowCount, armScaleSide])
  rw [hf, armScaleLevelList c hc, List.map_map]
  have hweight (z : ℚ) :
      lownerArmWeighted debit (cs.map (armScaleWindowCount c)) (fun s => 2 * s.restricted (c * z)) =
        lownerArmWeighted debit cs (fun s => 2 * s.restricted z) :=
    armScaleWeighted c debit cs _ _ (fun s _ => by rw [armScaleRestricted c hc])
  have hInfo : (cs.map (armScaleWindowCount c)).any (fun c => c.columns.levelInf || c.rows.levelInf) =
      cs.any (fun c => c.columns.levelInf || c.rows.levelInf) := by
    rw [List.any_map]
    congr 1
    funext s
    simp only [Function.comp_apply, armScaleWindowCount, armScaleLevelInf c hc]
  have hInfw : lownerArmWeighted debit (cs.map (armScaleWindowCount c))
      (fun s => 2 * s.restrictedInf) = lownerArmWeighted debit cs (fun s => 2 * s.restrictedInf) :=
    armScaleWeighted c debit cs _ _ (fun s _ => by rw [armScaleRestrictedInf c hc])
  simp only [Function.comp_def, hweight, hInfo, hInfw]

#print axioms armCandidateForms_scale

end CatalanCore.Uniform.Content.Generic.UR
