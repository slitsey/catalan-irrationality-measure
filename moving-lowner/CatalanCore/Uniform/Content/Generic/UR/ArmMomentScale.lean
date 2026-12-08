module

public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- A common coefficient multiplier fixes mass and scales the leading moment. -/
def armScaleMoment (c : ℚ) (m : ℚ × ℚ) : ℚ × ℚ := (m.1, c * m.2)

def armScaleJointRow (c : ℚ) (r : LownerJointRow ℚ) : LownerJointRow ℚ :=
  ⟨armScaleMoment c r.load, r.entries.map (c * ·)⟩

def armScaleJointFrame (c : ℚ) (A : LownerJointFrame ℚ) : LownerJointFrame ℚ :=
  ⟨A.columns.map (armScaleMoment c), A.rows.map (armScaleJointRow c)⟩

private def armScaleJointRead (c : ℚ) (r : List (ℚ × ℚ) × List (ℚ × ℚ)) :
    List (ℚ × ℚ) × List (ℚ × ℚ) :=
  (r.1.map (armScaleMoment c), r.2.map (armScaleMoment c))

private theorem armScaleLead (c : ℚ) (r : LownerJointRow ℚ) :
    (armScaleJointRow c r).entries.headD 0 = c * r.entries.headD 0 :=
  headD_map_zero (c * ·) (mul_zero c) r.entries

private theorem armScalePivot (c : ℚ) (hc : c ≠ 0) (rs : List (LownerJointRow ℚ)) :
    choosePivot (rs.map (armScaleJointRow c)) =
      (choosePivot rs).map (fun (p, rest) => (armScaleJointRow c p, rest.map (armScaleJointRow c))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, choosePivot, armScaleLead, mul_eq_zero, or_iff_right hc]
    split
    · rw [ih]
      cases choosePivot rs <;> rfl
    · rfl

private theorem armScaleDrop (c : ℚ) (rs : List (LownerJointRow ℚ)) :
    dropFirstColumn (rs.map (armScaleJointRow c)) =
      (dropFirstColumn rs).map (armScaleJointRow c) := by
  simp [dropFirstColumn, armScaleJointRow, List.map_map, ← List.map_tail, Function.comp_def]

private theorem armScaleEliminate (c : ℚ) (hc : c ≠ 0) (p : ℚ) (hp : p ≠ 0)
    (w a b d : ℚ) :
    w * b - (c * a) * (w * d) / (c * p) = w * (b - a * d / p) := by
  field_simp [hc, hp]

private theorem armScalePairUpdate (c : ℚ) (hc : c ≠ 0) (q q' p : ℚ) (hp : p ≠ 0)
    (b d : ℚ × ℚ) (a : ℚ) :
    updatePair (rationalStep q' (c * p)) (armScaleMoment c b) (armScaleMoment c d) (c * a) =
      (updatePair (rationalStep q p) b d a).map (armScaleMoment c) := by
  have hFirst : b.1 - d.1 * (c * a) / (c * p) = b.1 - d.1 * a / p := by
    rw [mul_comm d.1 (c * a), mul_comm d.1 a]
    simpa only [one_mul] using armScaleEliminate c hc p hp 1 a b.1 d.1
  simp only [updatePair, rationalStep, armScaleMoment, Option.bind_some, Option.map_some,
    hFirst, armScaleEliminate c hc p hp]

private theorem armMapMScale {α β γ δ : Type}
    (f : α → Option β) (g : γ → Option δ) (input : α → γ) (output : β → δ)
    (h : ∀ a, g (input a) = (f a).map output) (xs : List α) :
    (xs.map input).mapM g = (xs.mapM f).map (List.map output) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.mapM_cons, h]
    cases ha : f a <;> cases hb : xs.mapM f <;> simp [ha, hb, ih]

private theorem armScaleRowUpdate (c : ℚ) (hc : c ≠ 0) (q q' p : ℚ) (hp : p ≠ 0)
    (lead row : LownerJointRow ℚ) :
    updateJointRow (rationalStep q' (c * p)) (armScaleJointRow c lead) (armScaleJointRow c row) =
      (updateJointRow (rationalStep q p) lead row).map (armScaleJointRow c) := by
  have hEntries := armMapMScale
    (fun a : ℚ × ℚ => rationalStep q p a.1 (row.entries.headD 0) a.2)
    (fun a : ℚ × ℚ => rationalStep q' (c * p) a.1 (c * row.entries.headD 0) a.2)
    (Prod.map (c * ·) (c * ·)) (c * ·)
    (fun a => by simp [rationalStep, armScaleEliminate c hc p hp])
    (row.entries.tail.zip lead.entries.tail)
  have hPair := armScalePairUpdate c hc q q' p hp row.load lead.load (row.entries.headD 0)
  simp only [updateJointRow, armScaleJointRow, headD_map_zero (c * ·) (mul_zero c), ← List.map_tail,
    List.zip_map, hPair, hEntries]
  cases updatePair (rationalStep q p) row.load lead.load (row.entries.headD 0) <;>
    cases (row.entries.tail.zip lead.entries.tail).mapM
      (fun a => rationalStep q p a.1 (row.entries.headD 0) a.2) <;> rfl

private theorem armScaleFrameUpdate (c : ℚ) (hc : c ≠ 0) (q q' p : ℚ) (hp : p ≠ 0)
    (load : ℚ × ℚ) (cols : List (ℚ × ℚ)) (pivot : LownerJointRow ℚ)
    (rows : List (LownerJointRow ℚ)) :
    updateFrame (rationalStep q' (c * p)) (armScaleMoment c load) (cols.map (armScaleMoment c))
      (armScaleJointRow c pivot) (rows.map (armScaleJointRow c)) =
      (updateFrame (rationalStep q p) load cols pivot rows).map (armScaleJointFrame c) := by
  have hCols := armMapMScale
    (fun a : (ℚ × ℚ) × ℚ => updatePair (rationalStep q p) a.1 load a.2)
    (fun a : (ℚ × ℚ) × ℚ => updatePair (rationalStep q' (c * p)) a.1 (armScaleMoment c load) a.2)
    (Prod.map (armScaleMoment c) (c * ·)) (armScaleMoment c)
    (fun a => armScalePairUpdate c hc q q' p hp a.1 load a.2) (cols.zip pivot.entries.tail)
  have hRows := armMapMScale (updateJointRow (rationalStep q p) pivot)
    (updateJointRow (rationalStep q' (c * p)) (armScaleJointRow c pivot))
    (armScaleJointRow c) (armScaleJointRow c) (armScaleRowUpdate c hc q q' p hp pivot) rows
  unfold updateFrame
  simp only [armScaleJointRow, ← List.map_tail, List.zip_map, hCols]
  change (((cols.zip pivot.entries.tail).mapM
    (fun a => updatePair (rationalStep q p) a.1 load a.2)).map (List.map (armScaleMoment c))).bind
      (fun columns => ((rows.map (armScaleJointRow c)).mapM
        (updateJointRow (rationalStep q' (c * p)) (armScaleJointRow c pivot))).bind
          (fun nextRows => some (⟨columns, nextRows⟩ : LownerJointFrame ℚ))) = _
  rw [hRows]
  cases (cols.zip pivot.entries.tail).mapM
    (fun a => updatePair (rationalStep q p) a.1 load a.2) <;>
    cases rows.mapM (updateJointRow (rationalStep q p) pivot) <;> rfl

private theorem armScaleReadJoint (c : ℚ) (hc : c ≠ 0) (fuel : ℕ) (q q' : ℚ)
    (A : LownerJointFrame ℚ) :
    readJoint rationalStep (fun _ p => p) fuel q' (armScaleJointFrame c A) =
      (readJoint rationalStep (fun _ p => p) fuel q A).map (armScaleJointRead c) := by
  induction fuel generalizing q q' A with
  | zero =>
    rcases A with ⟨cols, rows⟩
    cases cols <;> simp [readJoint, armScaleJointFrame, armScaleJointRead, armScaleJointRow,
      List.map_map, Function.comp_def]
  | succ fuel ih =>
    rcases A with ⟨cols, rows⟩
    cases cols with
    | nil =>
      simp [readJoint, armScaleJointFrame, armScaleJointRead, armScaleJointRow,
        List.map_map, Function.comp_def]
    | cons load cols =>
      simp only [armScaleJointFrame, List.map_cons, readJoint, armScalePivot c hc]
      cases hp : choosePivot rows with
      | none =>
        simp only [Option.map_none, armScaleDrop]
        have h := ih q q' ⟨cols, dropFirstColumn rows⟩
        change readJoint rationalStep (fun _ p => p) fuel q'
          ⟨cols.map (armScaleMoment c), (dropFirstColumn rows).map (armScaleJointRow c)⟩ = _ at h
        rw [h]
        cases readJoint rationalStep (fun _ p => p) fuel q ⟨cols, dropFirstColumn rows⟩ <;> rfl
      | some chosen =>
        rcases chosen with ⟨pivot, rest⟩
        simp only [Option.map_some, armScaleLead]
        have hp0 := choosePivot_nonzero hp
        rw [armScaleFrameUpdate c hc q q' _ hp0]
        cases hu : updateFrame (rationalStep q (pivot.entries.headD 0)) load cols pivot rest with
        | none => rfl
        | some B =>
          simpa only [Option.map_some, Option.bind_some] using
            ih (pivot.entries.headD 0) (c * pivot.entries.headD 0) B

/-- The exact joint recurrence is invariant under one common nonzero coefficient
scale. The independent coordinates retain their mass and their moments scale by c. -/
theorem armJointMoments_scale (c : ℚ) (hc : c ≠ 0) (A : LownerJointFrame ℚ) :
    lownerJointMoments (armScaleJointFrame c A) =
      let m := lownerJointMoments A
      (m.1.map (armScaleMoment c), m.2.map (armScaleMoment c)) := by
  rw [lownerJointMoments_eq_reference, lownerJointMoments_eq_reference]
  have h := armScaleReadJoint c hc A.columns.length 1 1 A
  unfold lownerJointMomentsReference
  rw [show (armScaleJointFrame c A).columns.length = A.columns.length from List.length_map _, h]
  cases readJoint rationalStep (fun _ p => p) A.columns.length 1 A <;> rfl

#print axioms armJointMoments_scale

end CatalanCore.Uniform.Content.Generic.UR
