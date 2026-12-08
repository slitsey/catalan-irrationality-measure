module

public import CatalanCore.Linalg.Bareiss
public import CatalanCore.Linalg.PackedMatrix

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Linalg.PackedMatrix (forceNat)

/-- The two loads of a row are its mass and digit moment. -/
structure LownerJointRow (α : Type) where
  load : α × α
  entries : List α

structure LownerJointFrame (α : Type) where
  columns : List (α × α)
  rows : List (LownerJointRow α)

private def pairMap {α β : Type} (f : α → β) (p : α × α) : β × β :=
  (f p.1, f p.2)

private def LownerJointRow.mapValues {α β : Type} (f : α → β)
    (r : LownerJointRow α) : LownerJointRow β :=
  ⟨pairMap f r.load, r.entries.map f⟩

private def LownerJointFrame.mapValues {α β : Type} (f : α → β)
    (A : LownerJointFrame α) : LownerJointFrame β :=
  ⟨A.columns.map (pairMap f), A.rows.map (LownerJointRow.mapValues f)⟩

private def choosePivot {α : Type} [Zero α] [DecidableEq α] :
    List (LownerJointRow α) → Option (LownerJointRow α × List (LownerJointRow α))
  | [] => none
  | r :: rs =>
    if r.entries.headD 0 = 0 then
      (choosePivot rs).map fun (p, rest) => (p, r :: rest)
    else some (r, rs)

private def updatePair {α : Type} (step : α → α → α → Option α)
    (value pivot : α × α) (coef : α) : Option (α × α) :=
  (step value.1 pivot.1 coef).bind fun a =>
    (step value.2 pivot.2 coef).bind fun b => some (a, b)

private def updateJointRow {α : Type} [Zero α]
    (step : α → α → α → Option α) (pivot row : LownerJointRow α) :
    Option (LownerJointRow α) :=
  let rowLead := row.entries.headD 0
  (updatePair step row.load pivot.load rowLead).bind fun load =>
    ((row.entries.tail.zip pivot.entries.tail).mapM fun a => step a.1 rowLead a.2).bind
      fun entries => some ⟨load, entries⟩

private def updateFrame {α : Type} [Zero α]
    (step : α → α → α → Option α) (lead : α × α) (cols : List (α × α))
    (pivot : LownerJointRow α) (rows : List (LownerJointRow α)) :
    Option (LownerJointFrame α) :=
  ((cols.zip pivot.entries.tail).mapM fun a => updatePair step a.1 lead a.2).bind fun columns =>
    (rows.mapM (updateJointRow step pivot)).bind fun nextRows => some ⟨columns, nextRows⟩

private def dropFirstColumn {α : Type} (rows : List (LownerJointRow α)) :
    List (LownerJointRow α) :=
  rows.map fun r => { r with entries := r.entries.tail }

private def readJoint {α β : Type} [Zero α] [DecidableEq α]
    (step : α → α → α → α → α → Option α)
    (emit : α → (α × α) → β) :
    ℕ → α → LownerJointFrame α → Option (List β × List β)
  | 0, q, A =>
    if A.columns.isEmpty then some ([], A.rows.map (fun r => emit q r.load))
    else none
  | n + 1, q, A =>
    match A.columns with
    | [] => some ([], A.rows.map (fun r => emit q r.load))
    | c :: cs =>
      match choosePivot A.rows with
      | none =>
        (readJoint step emit n q ⟨cs, dropFirstColumn A.rows⟩).bind fun next =>
          some (emit q c :: next.1, next.2)
      | some (pivot, rest) =>
        let p := pivot.entries.headD 0
        (updateFrame (step q p) c cs pivot rest).bind (readJoint step emit n p)

private def rationalStep (_ p b a d : ℚ) : Option ℚ :=
  some (b - a * d / p)

/-- Exact simultaneous rational reference, with a fixed order of free coordinates. -/
def lownerJointMomentsReference (A : LownerJointFrame ℚ) :
    Option (List (ℚ × ℚ) × List (ℚ × ℚ)) :=
  readJoint rationalStep (fun _ p => p) A.columns.length 1 A

private def forceInt {β : Type} (i : ℤ) (k : ℤ → β) : β :=
  match i with
  | .ofNat n => forceNat n (fun v => k (.ofNat v))
  | .negSucc n => forceNat n (fun v => k (.negSucc v))

private theorem forceInt_eq {β : Type} (i : ℤ) (k : ℤ → β) : forceInt i k = k i := by
  cases i <;> simp [forceInt, CatalanCore.Linalg.PackedMatrix.forceNat_eq]

private def integerStep (previous pivot b a d : ℤ) : Option ℤ :=
  match CatalanCore.Linalg.exactQuot (pivot * b - a * d) previous with
  | none => none
  | some v => forceInt v some

private def inputValues (A : LownerJointFrame ℚ) : List ℚ :=
  (A.columns.flatMap fun (a, b) => [a, b]) ++
    A.rows.flatMap (fun r => r.load.1 :: r.load.2 :: r.entries)

private def commonDenominator (xs : List ℚ) : ℕ :=
  xs.foldr (fun r d => r.den.lcm d) 1

private def encode (d : ℤ) (r : ℚ) : ℤ :=
  forceInt (r.num * (d / (r.den : ℤ))) id

private def decode (d q n : ℤ) : ℚ :=
  Rat.divInt n (d * q)

private def integerMoments (A : LownerJointFrame ℚ) :
    Option (List (ℚ × ℚ) × List (ℚ × ℚ)) :=
  forceNat (commonDenominator (inputValues A)) fun d =>
    let frame := A.mapValues (encode (d : ℤ))
    readJoint integerStep (fun q p => pairMap (decode (d : ℤ) q) p)
      A.columns.length 1 frame

/-- A checked fraction-free joint read. The fallback has the same mathematical recurrence. -/
@[irreducible]
def lownerJointMoments (A : LownerJointFrame ℚ) : List (ℚ × ℚ) × List (ℚ × ℚ) :=
  match integerMoments A with
  | some value => value
  | none => (lownerJointMomentsReference A).getD ([], [])

private theorem integerStep_eq {q p b a d v : ℤ}
    (h : integerStep q p b a d = some v) : q ≠ 0 ∧ q * v = p * b - a * d := by
  simp only [integerStep, forceInt_eq] at h
  cases hx : CatalanCore.Linalg.exactQuot (p * b - a * d) q <;> simp [hx] at h
  subst v
  unfold CatalanCore.Linalg.exactQuot at hx
  split at hx
  · rename_i he
    refine ⟨he.1, ?_⟩
    rw [← Option.some.inj hx, mul_comm, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero he.2)]
  · contradiction


private theorem decoded_step {D q p b a c v : ℤ} (hD : D ≠ 0) (hp : p ≠ 0)
    (h : integerStep q p b a c = some v) (sourcePivot : ℚ) :
    rationalStep sourcePivot (decode D q p) (decode D q b) (decode D q a) (decode D q c) =
      some (decode D p v) := by
  obtain ⟨hq, hval⟩ := integerStep_eq h
  have hd' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hv' : (q : ℚ) * v = (p : ℚ) * b - (a : ℚ) * c := by exact_mod_cast hval
  unfold rationalStep decode
  simp only [Rat.divInt_eq_div, Int.cast_mul, Option.some.injEq]
  calc
    (b : ℚ) / ((D : ℚ) * q) -
          (a : ℚ) / ((D : ℚ) * q) * ((c : ℚ) / ((D : ℚ) * q)) /
            ((p : ℚ) / ((D : ℚ) * q)) =
        ((p : ℚ) * b - (a : ℚ) * c) / ((D : ℚ) * q * p) := by
      field_simp
      <;> ring
    _ = (v : ℚ) / ((D : ℚ) * p) := by
      rw [← hv']
      field_simp
      <;> ring

private theorem decode_zero (D q : ℤ) : decode D q 0 = 0 := by
  simp [decode, Rat.divInt_eq_div]

private theorem decode_eq_zero {D q n : ℤ} (hD : D ≠ 0) (hq : q ≠ 0) :
    decode D q n = 0 ↔ n = 0 := by
  simp [decode, Rat.divInt_eq_div, div_eq_zero_iff, hD, hq]

private theorem headD_map_zero {α β : Type} [Zero α] [Zero β]
    (f : α → β) (h0 : f 0 = 0) (xs : List α) :
    (xs.map f).headD 0 = f (xs.headD 0) := by
  simpa only [h0] using (List.headD_map (f := f) (l := xs) (a := (0 : α)))

private theorem choosePivot_map {α β : Type} [Zero α] [DecidableEq α]
    [Zero β] [DecidableEq β] (f : α → β) (h0 : f 0 = 0)
    (hz : ∀ a, f a = 0 ↔ a = 0) (rows : List (LownerJointRow α)) :
    choosePivot (rows.map (LownerJointRow.mapValues f)) =
      (choosePivot rows).map (fun (p, rest) =>
        (p.mapValues f, rest.map (LownerJointRow.mapValues f))) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, choosePivot, LownerJointRow.mapValues,
      headD_map_zero f h0, hz]
    by_cases h : r.entries.headD 0 = 0
    · simp only [if_pos h]
      rw [ih]
      cases choosePivot rows <;> rfl
    · simp only [if_neg h]
      rfl

private theorem choosePivot_nonzero {α : Type} [Zero α] [DecidableEq α]
    {rows : List (LownerJointRow α)} {p : LownerJointRow α}
    {rest : List (LownerJointRow α)} (h : choosePivot rows = some (p, rest)) :
    p.entries.headD 0 ≠ 0 := by
  induction rows generalizing rest with
  | nil => simp [choosePivot] at h
  | cons r rows ih =>
    by_cases hz : r.entries.headD 0 = 0
    · simp only [choosePivot, if_pos hz] at h
      cases hx : choosePivot rows with
      | none => simp [hx] at h
      | some step =>
        rcases step with ⟨a, b⟩
        have he : a = p := congrArg Prod.fst (Option.some.inj (by simpa only [hx, Option.map_some] using h))
        subst a
        exact ih hx
    · simp only [choosePivot, if_neg hz, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ hz


private theorem mapM_map_of_some {α β γ δ : Type} (f : α → β)
    (g : γ → δ) (r : α → Option γ) (s : β → Option δ)
    (hf : ∀ x v, r x = some v → s (f x) = some (g v))
    (xs : List α) {ys : List γ} (h : xs.mapM r = some ys) :
    (xs.map f).mapM s = some (ys.map g) := by
  induction xs generalizing ys with
  | nil =>
    have h' : some [] = some ys := h
    cases Option.some.inj h'
    rfl
  | cons x xs ih =>
    cases hx : r x with
    | none =>
      rw [List.mapM_cons] at h
      simp [hx] at h
    | some v =>
      cases htail : xs.mapM r with
      | none =>
        rw [List.mapM_cons] at h
        simp [hx, htail] at h
      | some tail =>
        have hout : v :: tail = ys := by
          rw [List.mapM_cons] at h
          simpa [hx, htail] using h
        subst ys
        simp only [List.map_cons, List.mapM_cons]
        simp [hf x v hx, ih htail]


private theorem updatePair_map {α β : Type} (f g : α → β)
    (step : α → α → α → Option α) (target : β → β → β → Option β)
    (hs : ∀ b a d z, step b a d = some z → target (f b) (f a) (f d) = some (g z))
    (c lead : α × α) (u : α) {out : α × α} (h : updatePair step c lead u = some out) :
    updatePair target (pairMap f c) (pairMap f lead) (f u) = some (pairMap g out) := by
  simp only [updatePair, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  simp only [updatePair, pairMap, hs _ _ _ _ ha, hs _ _ _ _ hb, Option.bind_some]

private theorem updateJointRow_map {α β : Type} [Zero α] [Zero β] (f g : α → β)
    (h0 : f 0 = 0) (step : α → α → α → Option α) (target : β → β → β → Option β)
    (hs : ∀ b a d z, step b a d = some z → target (f b) (f a) (f d) = some (g z))
    (p r : LownerJointRow α) {out : LownerJointRow α}
    (h : updateJointRow step p r = some out) :
    updateJointRow target (p.mapValues f) (r.mapValues f) = some (out.mapValues g) := by
  simp only [updateJointRow, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨load, hl, entries, hd, rfl⟩ := h
  have hLoad := updatePair_map f g step target hs r.load p.load (r.entries.headD 0) hl
  have hEntries := mapM_map_of_some (Prod.map f f) g
    (fun a : α × α => step a.1 (r.entries.headD 0) a.2)
    (fun a => target a.1 (f (r.entries.headD 0)) a.2)
    (fun a _ h => hs _ _ _ _ h) _ hd
  simp only [updateJointRow, LownerJointRow.mapValues, headD_map_zero f h0,
    ← List.map_tail, List.zip_map, hLoad, hEntries, Option.bind_some]

private theorem updateFrame_map {α β : Type} [Zero α] [Zero β] (f g : α → β)
    (h0 : f 0 = 0) (step : α → α → α → Option α) (target : β → β → β → Option β)
    (hs : ∀ b a d z, step b a d = some z → target (f b) (f a) (f d) = some (g z))
    (c : α × α) (cs : List (α × α)) (p : LownerJointRow α)
    (rows : List (LownerJointRow α)) {out : LownerJointFrame α}
    (h : updateFrame step c cs p rows = some out) :
    updateFrame target (pairMap f c) (cs.map (pairMap f)) (p.mapValues f)
      (rows.map (LownerJointRow.mapValues f)) = some (out.mapValues g) := by
  simp only [updateFrame, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨cols', hc, rows', hr, rfl⟩ := h
  have hCols := mapM_map_of_some (Prod.map (pairMap f) f) (pairMap g)
    (fun a : (α × α) × α => updatePair step a.1 c a.2)
    (fun a => updatePair target a.1 (pairMap f c) a.2)
    (fun a _ ha => updatePair_map f g step target hs a.1 c a.2 ha) _ hc
  have hRows := mapM_map_of_some (LownerJointRow.mapValues f) (LownerJointRow.mapValues g)
    (updateJointRow step p) (updateJointRow target (p.mapValues f))
    (fun r _ h => updateJointRow_map f g h0 step target hs p r h) _ hr
  simp only [updateFrame, LownerJointFrame.mapValues, LownerJointRow.mapValues,
    ← List.map_tail, List.zip_map, hCols, Option.bind_some]
  change ((rows.map (LownerJointRow.mapValues f)).mapM
    (updateJointRow target (p.mapValues f))).bind _ = _
  rw [hRows]
  rfl

private theorem dropFirstColumn_map {α β : Type} (f : α → β) (rs : List (LownerJointRow α)) :
    (dropFirstColumn rs).map (LownerJointRow.mapValues f) =
      dropFirstColumn (rs.map (LownerJointRow.mapValues f)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [dropFirstColumn, LownerJointRow.mapValues, List.map_map, ← List.map_tail,
      Function.comp_def]

private theorem readJoint_integer_sound (D : ℤ) (hD : D ≠ 0) (fuel : ℕ)
    (q : ℤ) (hq : q ≠ 0) (rq : ℚ) (A : LownerJointFrame ℤ)
    (out : List (ℚ × ℚ) × List (ℚ × ℚ))
    (h : readJoint integerStep (fun q v => pairMap (decode D q) v) fuel q A = some out) :
    readJoint rationalStep (fun _ v => v) fuel rq (A.mapValues (decode D q)) = some out := by
  induction fuel generalizing q rq A out with
  | zero =>
    simpa [readJoint, LownerJointFrame.mapValues, LownerJointRow.mapValues,
      List.map_map, Function.comp_def] using h
  | succ n ih =>
    rcases A with ⟨cs, rows⟩
    cases cs with
    | nil =>
      simpa [readJoint, LownerJointFrame.mapValues, LownerJointRow.mapValues,
        List.map_map, Function.comp_def] using h
    | cons c cs =>
      have hP := choosePivot_map (decode D q) (decode_zero D q)
        (fun _ => decode_eq_zero hD hq) rows
      cases hp : choosePivot rows with
      | none =>
        have hs : ∃ next,
            readJoint integerStep (fun q v => pairMap (decode D q) v) n q
              ⟨cs, dropFirstColumn rows⟩ = some next ∧
            (pairMap (decode D q) c :: next.1, next.2) = out := by
          simpa only [readJoint, hp, Option.bind_eq_some_iff, Option.some.injEq] using h
        obtain ⟨next, hn, rfl⟩ := hs
        have hi := ih q hq rq ⟨cs, dropFirstColumn rows⟩ next hn
        simp only [LownerJointFrame.mapValues, dropFirstColumn_map] at hi
        simp only [readJoint, LownerJointFrame.mapValues, List.map_cons, hP, hp,
          Option.map_none, hi, Option.bind_some]
      | some p =>
        rcases p with ⟨pivot, rest⟩
        let z := pivot.entries.headD 0
        have hz : z ≠ 0 := choosePivot_nonzero hp
        have hs : ∃ next, updateFrame (integerStep q z) c cs pivot rest = some next ∧
            readJoint integerStep (fun q v => pairMap (decode D q) v) n z next = some out := by
          simpa only [readJoint, hp, z, Option.bind_eq_some_iff] using h
        obtain ⟨next, hw, hn⟩ := hs
        have hr := updateFrame_map (decode D q) (decode D z) (decode_zero D q)
          (integerStep q z) (rationalStep rq (decode D q z))
          (fun _ _ _ _ h => decoded_step hD hz h rq) c cs pivot rest hw
        have hi := ih z hz (decode D q z) next out hn
        simp only [readJoint, LownerJointFrame.mapValues, List.map_cons, hP, hp,
          Option.map_some, LownerJointRow.mapValues, headD_map_zero _ (decode_zero D q)] at ⊢
        change (updateFrame (rationalStep rq (decode D q z)) (pairMap (decode D q) c)
          (cs.map (pairMap (decode D q))) (pivot.mapValues (decode D q))
          (rest.map (LownerJointRow.mapValues (decode D q)))).bind _ = _
        rw [hr, Option.bind_some]
        exact hi

private theorem commonDenominator_pos (xs : List ℚ) : 0 < commonDenominator xs := by
  induction xs with
  | nil => decide
  | cons a xs ih => exact Nat.lcm_pos a.den_pos ih

private theorem den_dvd_commonDenominator {xs : List ℚ} {r : ℚ} (h : r ∈ xs) :
    r.den ∣ commonDenominator xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with hEq | hr
    · subst a
      exact Nat.dvd_lcm_left _ _
    · exact (ih hr).trans (Nat.dvd_lcm_right _ _)

private theorem decode_encode (d : ℤ) (hd : d ≠ 0) (r : ℚ)
    (hden : (r.den : ℤ) ∣ d) : decode d 1 (encode d r) = r := by
  let k := d / (r.den : ℤ)
  have he : k * (r.den : ℤ) = d := Int.ediv_mul_cancel hden
  have hn : k ≠ 0 := fun hk => hd (by simpa [hk] using he.symm)
  simp only [decode, mul_one, encode, forceInt_eq, id_eq]
  calc
    Rat.divInt (r.num * k) d =
        Rat.divInt (r.num * k) ((r.den : ℤ) * k) := by rw [mul_comm (r.den : ℤ), he]
    _ = Rat.divInt r.num r.den := Rat.divInt_mul_right hn
    _ = r := Rat.num_divInt_den r

private theorem decodeInput (A : LownerJointFrame ℚ) :
    let D : ℤ := commonDenominator (inputValues A)
    (A.mapValues (encode D)).mapValues (decode D 1) = A := by
  dsimp only
  let D : ℤ := commonDenominator (inputValues A)
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact_mod_cast (commonDenominator_pos (inputValues A)).ne'
  have read (r : ℚ) (hr : r ∈ inputValues A) : decode D 1 (encode D r) = r :=
    decode_encode D hD r (by
      dsimp only [D]
      exact_mod_cast den_dvd_commonDenominator hr)
  have hc : (A.columns.map (pairMap (encode D))).map (pairMap (decode D 1)) = A.columns := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id A.columns]
    apply List.map_congr_left
    intro p hp
    have mem (x : ℚ) (hx : x ∈ [p.1, p.2]) : x ∈ inputValues A :=
      List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨p, hp, hx⟩))
    rcases p with ⟨a, b⟩
    simp only [Function.comp_apply, pairMap, id_eq]
    rw [read a (mem a (by simp)), read b (mem b (by simp))]
  have hr : (A.rows.map (LownerJointRow.mapValues (encode D))).map
      (LownerJointRow.mapValues (decode D 1)) = A.rows := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id A.rows]
    apply List.map_congr_left
    intro r hr
    have mem (x : ℚ) (hx : x ∈ r.load.1 :: r.load.2 :: r.entries) : x ∈ inputValues A :=
      List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨r, hr, hx⟩))
    have he : (r.entries.map (encode D)).map (decode D 1) = r.entries := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id r.entries]
      apply List.map_congr_left
      intro x hx
      exact read x (mem x (by simp [hx]))
    rcases r with ⟨⟨a, b⟩, es⟩
    simp only [Function.comp_apply, LownerJointRow.mapValues, pairMap, id_eq] at ⊢
    rw [read a (mem a (by simp)), read b (mem b (by simp)), he]
  change (⟨(A.columns.map (pairMap (encode D))).map (pairMap (decode D 1)),
    (A.rows.map (LownerJointRow.mapValues (encode D))).map
      (LownerJointRow.mapValues (decode D 1))⟩ : LownerJointFrame ℚ) = _
  rw [hc, hr]

private theorem integerMoments_sound (A : LownerJointFrame ℚ)
    (out : List (ℚ × ℚ) × List (ℚ × ℚ)) (h : integerMoments A = some out) :
    lownerJointMomentsReference A = some out := by
  let D : ℤ := commonDenominator (inputValues A)
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact_mod_cast (commonDenominator_pos (inputValues A)).ne'
  unfold integerMoments at h
  rw [CatalanCore.Linalg.PackedMatrix.forceNat_eq] at h
  have H := readJoint_integer_sound D hD A.columns.length 1 (by decide) 1 _ out h
  rw [decodeInput A] at H
  exact H

/-- The fast integer branch and its rational fallback equal the same exact reference. -/
theorem lownerJointMoments_eq_reference (A : LownerJointFrame ℚ) :
    lownerJointMoments A = (lownerJointMomentsReference A).getD ([], []) := by
  unfold lownerJointMoments
  cases h : integerMoments A with
  | none => rfl
  | some r => rw [integerMoments_sound A r h]; rfl

#print axioms lownerJointMoments_eq_reference

end CatalanCore.Uniform.Content.Generic.UR
