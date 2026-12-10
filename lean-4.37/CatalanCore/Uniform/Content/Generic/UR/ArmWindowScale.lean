module

public import CatalanCore.Uniform.Content.Generic.UR.ArmCandidateScale
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

def armScaleDigit (c : ℚ) (v : LownerDigit) : LownerDigit :=
  ⟨c * v.value, c * v.derivative⟩

def armScaleHurwitzTerm (c : ℚ) (t : LownerHurwitzTerm) : LownerHurwitzTerm :=
  { t with coefficient := c * t.coefficient }

def armScalePrefix (c : ℚ) (s : LownerHurwitzTerm × Array LownerDigit) :
    LownerHurwitzTerm × Array LownerDigit :=
  (armScaleHurwitzTerm c s.1, s.2.map (armScaleDigit c))

private theorem armScaleDigit_zero (c : ℚ) : armScaleDigit c LownerDigit.zero = LownerDigit.zero := by
  simp [armScaleDigit, LownerDigit.zero]

private theorem armScaleDigit_add (c : ℚ) (a b : LownerDigit) :
    (armScaleDigit c a).add (armScaleDigit c b) = armScaleDigit c (a.add b) := by
  simp [armScaleDigit, LownerDigit.add, mul_add]

private theorem armScaleDigit_getD (c : ℚ) (d : Option LownerDigit) :
    (d.map (armScaleDigit c)).getD LownerDigit.zero =
      armScaleDigit c (d.getD LownerDigit.zero) := by
  cases d <;> simp [armScaleDigit_zero]

private theorem armScaleHurwitz_digit (c : ℚ) (t : LownerHurwitzTerm) (k : ℕ) :
    (armScaleHurwitzTerm c t).digit k = armScaleDigit c (t.digit k) := by
  simp [LownerHurwitzTerm.digit, armScaleHurwitzTerm, armScaleDigit, div_eq_mul_inv] <;> ring <;> simp

theorem armScaleHurwitz_prefix (c : ℚ) (t : LownerHurwitzTerm) (n : ℕ) :
    (armScaleHurwitzTerm c t).prefix n = (t.prefix n).map (armScaleDigit c) := by
  unfold LownerHurwitzTerm.prefix
  let step (s : LownerHurwitzTerm) (ds : Array LownerDigit) (k : ℕ) :=
    ds.push ((ds.back?.getD LownerDigit.zero).add (s.digit k))
  have hStep (ds : Array LownerDigit) (k : ℕ) :
      step (armScaleHurwitzTerm c t) (ds.map (armScaleDigit c)) k =
        (step t ds k).map (armScaleDigit c) := by
    simp [step, armScaleHurwitz_digit, armScaleDigit_getD, armScaleDigit_add]
  have hFold (ks : List ℕ) (ds : Array LownerDigit) :
      ks.foldl (step (armScaleHurwitzTerm c t)) (ds.map (armScaleDigit c)) =
        (ks.foldl (step t) ds).map (armScaleDigit c) := by
    induction ks generalizing ds with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons, List.foldl_cons, hStep]
      exact ih _
  have hStart : (#[LownerDigit.zero]).map (armScaleDigit c) = #[LownerDigit.zero] := by
    rw [show #[LownerDigit.zero] = (#[] : Array LownerDigit).push LownerDigit.zero from rfl]
    simp only [Array.map_push, Array.map_empty, armScaleDigit_zero]
  simpa only [step, hStart] using hFold (List.range n) #[LownerDigit.zero]

private theorem armBlockEntry_scale (c : ℚ) (digits : ℕ → LownerDigit) (i j : ℕ) :
    lownerBlockEntry (armScaleDigit c ∘ digits) i j = c * lownerBlockEntry digits i j := by
  by_cases h : i = j <;>
    simp [lownerBlockEntry, h, armScaleDigit, ← mul_sub, mul_div_assoc]

private def armKeyStep (n j : ℕ) (a : LownerDigit)
    (s : (LownerHurwitzTerm × Array LownerDigit) × ℤ) : LownerDigit :=
  let count := min n ((j : ℤ) + s.2).toNat
  a.add (s.1.2[count]?.getD LownerDigit.zero)

private def armKeyDigits (n : ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (key : LownerArmReadKey) (j : ℕ) : LownerDigit :=
  let ds := ((List.range key.upper).map fun i =>
    (sources.zip key.offsets).foldl (armKeyStep n i) LownerDigit.zero).toArray
  ds[j]?.getD LownerDigit.zero

private theorem armKeyDigits_scale (c : ℚ) (n : ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerArmReadKey) :
    armKeyDigits n (sources.map (armScalePrefix c)) key =
      armScaleDigit c ∘ armKeyDigits n sources key := by
  have h (j : ℕ) (ss : List (LownerHurwitzTerm × Array LownerDigit))
      (ks : List ℤ) (d : LownerDigit) :
      ((ss.map (armScalePrefix c)).zip ks).foldl (armKeyStep n j) (armScaleDigit c d) =
        armScaleDigit c ((ss.zip ks).foldl (armKeyStep n j) d) := by
    induction ss generalizing ks d with
    | nil => rfl
    | cons a ss ih =>
      cases ks with
      | nil => rfl
      | cons k ks =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have he : armKeyStep n j (armScaleDigit c d) (armScalePrefix c a, k) =
            armScaleDigit c (armKeyStep n j d (a, k)) := by
          simp [armKeyStep, armScalePrefix, armScaleDigit_getD, armScaleDigit_add]
        rw [he]
        exact ih _ _
  have hf (j : ℕ) :
      ((sources.map (armScalePrefix c)).zip key.offsets).foldl (armKeyStep n j) LownerDigit.zero =
        armScaleDigit c ((sources.zip key.offsets).foldl (armKeyStep n j) LownerDigit.zero) := by
    simpa only [armScaleDigit_zero] using h j sources key.offsets LownerDigit.zero
  have hMap :
      ((List.range key.upper).map fun i =>
        ((sources.map (armScalePrefix c)).zip key.offsets).foldl (armKeyStep n i) LownerDigit.zero) =
      (((List.range key.upper).map fun i =>
        (sources.zip key.offsets).foldl (armKeyStep n i) LownerDigit.zero).map (armScaleDigit c)) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => hf j
  funext j
  simp only [armKeyDigits, Function.comp_apply, hMap, List.getElem?_toArray, List.getElem?_map,
    armScaleDigit_getD]

private def armKeyFrame (key : LownerArmReadKey) (digits : ℕ → LownerDigit) : LownerJointFrame ℚ :=
  let bounds : LownerLabelBounds := ⟨key.lower, key.upper⟩
  let rows := bounds.labels 0
  let cols := bounds.labels 1
  let load (i : ℕ) : ℚ × ℚ := (1, (digits i).value)
  ⟨cols.map load, rows.map fun i => ⟨load i, cols.map (lownerBlockEntry digits i)⟩⟩

private theorem armKeyFrame_scale (c : ℚ) (key : LownerArmReadKey) (digits : ℕ → LownerDigit) :
    armKeyFrame key (armScaleDigit c ∘ digits) = armScaleJointFrame c (armKeyFrame key digits) := by
  simp [armKeyFrame, armScaleJointFrame, armScaleJointRow, armScaleMoment, armScaleDigit,
    List.map_map, Function.comp_def]
  intro i _ j _
  exact armBlockEntry_scale c digits i j

private theorem armEarlyCount_scale (c : ℚ) (hc : c ≠ 0) (digits : ℕ → LownerDigit)
    (early : ℕ → Bool) (rows cols : List ℕ) :
    lownerArmEarlyCount (armScaleDigit c ∘ digits) early rows cols =
      lownerArmEarlyCount digits early rows cols := by
  have h (a : ℚ) : (c * a == 0) = (a == 0) := by
    by_cases he : a = 0
    · simp [he]
    · simp [he, mul_ne_zero hc he]
  simp [lownerArmEarlyCount, armBlockEntry_scale, h]

private theorem armReadKey_scale (c : ℚ) (hc : c ≠ 0) (n : ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerArmReadKey) :
    lownerReadWindowKey n (sources.map (armScalePrefix c)) key =
      let r := lownerReadWindowKey n sources key
      (armScaleSide c r.1, armScaleSide c r.2) := by
  let bs : LownerLabelBounds := ⟨key.lower, key.upper⟩
  let early (j : ℕ) : Bool := decide (j < key.earlyStop)
  let read (digits : ℕ → LownerDigit) : LownerArmSide × LownerArmSide :=
    let moments := lownerJointMoments (armKeyFrame key digits)
    (⟨moments.1, lownerArmEarlyCount digits early (bs.labels 0) (bs.labels 1)⟩,
      ⟨moments.2, lownerArmEarlyCount digits early (bs.labels 1) (bs.labels 0)⟩)
  change read (armKeyDigits n (sources.map (armScalePrefix c)) key) =
    let r := read (armKeyDigits n sources key)
    (armScaleSide c r.1, armScaleSide c r.2)
  rw [armKeyDigits_scale]
  simp only [read, armKeyFrame_scale, armJointMoments_scale c hc, armEarlyCount_scale c hc, armScaleSide]

private theorem armWindowKey_scale (c : ℚ) (i : LownerFormulaIndex) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (w : LownerFormulaWindow) :
    lownerWindowKey i heads (sources.map (armScalePrefix c)) w = lownerWindowKey i heads sources w := by
  simp [lownerWindowKey, armScalePrefix, armScaleHurwitzTerm, List.map_map, Function.comp_def]
  intros
  rfl

/-- Each window's depth, pole counts and early mask agree under a nonzero common
multiplier. The exact counted winning lines therefore agree. -/
theorem armIndexTerms_scale (c : ℚ) (hc : c ≠ 0) (debit : ℚ) (i : LownerFormulaIndex)
    (view : LownerCutGroups) (periods : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerArmIndexTerms debit i view periods heads (sources.map (armScalePrefix c)) =
      lownerArmIndexTerms debit i view periods heads sources := by
  have hp : lownerArmPaired (sources.map (armScalePrefix c)) = lownerArmPaired sources := by
    simp only [lownerArmPaired, List.any_map]
    rfl
  simp only [lownerArmIndexTerms, armWindowKey_scale, hp]
  have he : view.windows.map (fun w =>
      lownerApplyWindowRead (lownerArmPaired sources) w (lownerReadWindowKey periods (sources.map (armScalePrefix c))
        (lownerWindowKey i heads sources w))) =
      (view.windows.map (fun w =>
        lownerApplyWindowRead (lownerArmPaired sources) w (lownerReadWindowKey periods sources (lownerWindowKey i heads sources w)))).map
          (armScaleWindowCount c) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    simp [Function.comp_def, lownerApplyWindowRead, armReadKey_scale c hc, armScaleWindowCount]
  rw [he, armCandidateForms_scale c hc]

#print axioms armScaleHurwitz_prefix
#print axioms armIndexTerms_scale

end CatalanCore.Uniform.Content.Generic.UR
