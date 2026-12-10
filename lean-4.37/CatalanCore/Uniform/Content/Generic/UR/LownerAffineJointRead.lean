module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial LownerAffinePoly -- kernel-ok: polynomial namespace used by the proof-side interpretation
open CatalanCore.Linalg.PackedMatrix (forceNat)

abbrev AffineRationalFunction := FractionRing (Polynomial ℤ) -- kernel-ok: rational-function type used only in soundness statements

abbrev AffineTaggedMoments := Normal × (Normal × Normal)

private def affineOne : Normal := Normal.ofList [1]

private def forceAffineCoefficients {β : Type} : List ℤ → (List ℤ → β) → β
  | [], next => next []
  | x :: xs, next => forceInt x fun x =>
    forceAffineCoefficients xs fun tail => next (x :: tail)

private theorem forceAffineCoefficients_eq {β : Type} (c : List ℤ) (next : List ℤ → β) :
    forceAffineCoefficients c next = next c := by
  induction c generalizing next with
  | nil => rfl
  | cons x xs ih => simp only [forceAffineCoefficients, forceInt_eq, ih]

private def forceAffineNormal {β : Type} (a : Normal) (next : Normal → β) : β :=
  forceAffineCoefficients a.1 (fun cs => next (Normal.ofList cs))

private theorem forceAffineNormal_eq {β : Type} (a : Normal) (next : Normal → β) :
    forceAffineNormal a next = next a := by
  rw [forceAffineNormal, forceAffineCoefficients_eq]
  have h : Normal.ofList a.1 = a := Subtype.ext a.property
  rw [h]

private def affineFractionFreeStep (q p b a d : Normal) : Option Normal :=
  let v := (p.mul b).sub (a.mul d)
  if q = affineOne then forceAffineNormal v some
  else (v.exactDiv q).bind fun z => forceAffineNormal z some

private theorem affineFractionFreeStep_poly {q p b a d v : Normal}
    (h : affineFractionFreeStep q p b a d = some v) :
    p.poly * b.poly - a.poly * d.poly = q.poly * v.poly := by
  by_cases hq : q = affineOne
  · simp only [affineFractionFreeStep, ite_eq_left hq, forceAffineNormal_eq,
      Option.some.injEq] at h
    subst v
    simp [hq, affineOne, LownerAffinePoly.denote]
  · simp only [affineFractionFreeStep, ite_eq_right hq, forceAffineNormal_eq] at h
    obtain ⟨z, hz, hv⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj hv
    simpa using Normal.exactDiv_poly hz

private def tagAffineMoments (q : Normal) (v : Normal × Normal) : AffineTaggedMoments :=
  (q, v)

/-- The existing simultaneous two-sided Bareiss reader, with its exact
quotient performed on integer coefficient lists. -/
def lownerAffineJointRead (A : LownerJointFrame Normal) :
    Option (List AffineTaggedMoments × List AffineTaggedMoments) :=
  readJoint affineFractionFreeStep tagAffineMoments A.columns.length (Normal.ofList [1]) A

private noncomputable def raw (a : Normal) : AffineRationalFunction :=
  algebraMap (Polynomial ℤ) AffineRationalFunction a.poly

private theorem raw_eq_zero (a : Normal) : raw a = 0 ↔ a = 0 := by
  rw [raw, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℤ) AffineRationalFunction)]
  exact Normal.poly_eq_zero_iff a

private noncomputable def decodeAffine (D : AffineRationalFunction) (q a : Normal) :
    AffineRationalFunction :=
  raw a / (D * raw q)

private noncomputable def decodeTaggedAffine (D : AffineRationalFunction)
    (v : AffineTaggedMoments) : AffineRationalFunction × AffineRationalFunction :=
  pairMap (decodeAffine D v.1) v.2

private noncomputable def affineReferenceStep (_ p b a d : AffineRationalFunction) :
    Option AffineRationalFunction :=
  some (b - a * d / p)

private theorem decodeAffine_zero (D : AffineRationalFunction) (q : Normal) :
    decodeAffine D q 0 = 0 := by simp [decodeAffine, raw]

private theorem decodeAffine_eq_zero {D : AffineRationalFunction} (hD : D ≠ 0)
    {q : Normal} (hq : q ≠ 0) (a : Normal) :
    decodeAffine D q a = 0 ↔ a = 0 := by
  simp [decodeAffine, div_eq_zero_iff, hD, raw_eq_zero, hq]

private theorem affine_decoded_step {D : AffineRationalFunction} (hD : D ≠ 0)
    {q p b a d v : Normal} (hq : q ≠ 0) (hp : p ≠ 0)
    (h : affineFractionFreeStep q p b a d = some v) (r : AffineRationalFunction) :
    affineReferenceStep r (decodeAffine D q p) (decodeAffine D q b)
      (decodeAffine D q a) (decodeAffine D q d) = some (decodeAffine D p v) := by
  have hq' : raw q ≠ 0 := (raw_eq_zero q).not.mpr hq
  have hp' : raw p ≠ 0 := (raw_eq_zero p).not.mpr hp
  have hh := affineFractionFreeStep_poly h
  have hvalue : raw p * raw b - raw a * raw d = raw q * raw v := by
    simpa only [raw, map_sub, map_mul] using congrArg
      (algebraMap (Polynomial ℤ) AffineRationalFunction) hh
  simp only [affineReferenceStep, decodeAffine, Option.some.injEq]
  calc
    raw b / (D * raw q) -
      raw a / (D * raw q) * (raw d / (D * raw q)) / (raw p / (D * raw q)) =
        (raw p * raw b - raw a * raw d) / (D * raw q * raw p) := by
      field_simp
    _ = raw v / (D * raw p) := by
      rw [hvalue]
      field_simp

private theorem readAffineJoint_sound (D : AffineRationalFunction) (hD : D ≠ 0)
    (fuel : ℕ) (q : Normal) (hq : q ≠ 0) (rq : AffineRationalFunction)
    (A : LownerJointFrame Normal)
    (out : List AffineTaggedMoments × List AffineTaggedMoments)
    (h : readJoint affineFractionFreeStep tagAffineMoments fuel q A = some out) :
    readJoint affineReferenceStep (fun _ v => v) fuel rq (A.mapValues (decodeAffine D q)) =
      some (out.1.map (decodeTaggedAffine D), out.2.map (decodeTaggedAffine D)) := by
  induction fuel generalizing q rq A out with
  | zero =>
    cases A with
    | mk cs rows =>
      cases cs with
      | nil =>
        simp only [readJoint, List.isEmpty_nil, ite_true, Option.some.injEq] at h
        subst out
        simp [readJoint, LownerJointFrame.mapValues, LownerJointRow.mapValues, List.map_map,
          Function.comp_def, decodeTaggedAffine, tagAffineMoments]
      | cons c cs => simp [readJoint] at h
  | succ n ih =>
    rcases A with ⟨cs, rows⟩
    cases cs with
    | nil =>
      simp only [readJoint, Option.some.injEq] at h
      subst out
      simp [readJoint, LownerJointFrame.mapValues, LownerJointRow.mapValues, List.map_map,
        Function.comp_def, decodeTaggedAffine, tagAffineMoments]
    | cons c cs =>
      have hP := choosePivot_map (decodeAffine D q) (decodeAffine_zero D q)
        (decodeAffine_eq_zero hD hq) rows
      cases hp : choosePivot rows with
      | none =>
        have hs : ∃ next,
            readJoint affineFractionFreeStep tagAffineMoments n q
              ⟨cs, dropFirstColumn rows⟩ = some next ∧
            (tagAffineMoments q c :: next.1, next.2) = out := by
          simpa only [readJoint, hp, Option.bind_eq_some_iff, Option.some.injEq] using h
        obtain ⟨next, hn, rfl⟩ := hs
        have hi := ih q hq rq ⟨cs, dropFirstColumn rows⟩ next hn
        simp only [LownerJointFrame.mapValues, dropFirstColumn_map] at hi
        simp only [readJoint, LownerJointFrame.mapValues, List.map_cons, hP, hp,
          Option.map_none, hi, Option.bind_some, decodeTaggedAffine, tagAffineMoments]
      | some p =>
        rcases p with ⟨pivot, rest⟩
        let z := pivot.entries.headD 0
        have hz : z ≠ 0 := choosePivot_nonzero hp
        have hs : ∃ next, updateFrame (affineFractionFreeStep q z) c cs pivot rest = some next ∧
            readJoint affineFractionFreeStep tagAffineMoments n z next = some out := by
          simpa only [readJoint, hp, z, Option.bind_eq_some_iff] using h
        obtain ⟨next, hw, hn⟩ := hs
        have hr := updateFrame_map (decodeAffine D q) (decodeAffine D z) (decodeAffine_zero D q)
          (affineFractionFreeStep q z) (affineReferenceStep rq (decodeAffine D q z))
          (fun _ _ _ _ h => affine_decoded_step hD hq hz h rq) c cs pivot rest hw
        have hi := ih z hz (decodeAffine D q z) next out hn
        simp only [readJoint, LownerJointFrame.mapValues, List.map_cons, hP, hp,
          Option.map_some, LownerJointRow.mapValues, headD_map_zero _ (decodeAffine_zero D q)]
        change (updateFrame (affineReferenceStep rq (decodeAffine D q z)) (pairMap (decodeAffine D q) c)
          (cs.map (pairMap (decodeAffine D q))) (pivot.mapValues (decodeAffine D q))
          (rest.map (LownerJointRow.mapValues (decodeAffine D q)))).bind _ = _
        rw [hr, Option.bind_some]
        exact hi

/-- A field-valued reference on the same scaled input frame. -/
noncomputable def lownerAffineJointReference (D : AffineRationalFunction)
    (A : LownerJointFrame Normal) :
    Option (List (AffineRationalFunction × AffineRationalFunction) ×
      List (AffineRationalFunction × AffineRationalFunction)) :=
  readJoint affineReferenceStep (fun _ v => v) A.columns.length 1
    (A.mapValues (decodeAffine D (Normal.ofList [1])))

theorem lownerAffineJointRead_sound (D : AffineRationalFunction) (hD : D ≠ 0)
    (A : LownerJointFrame Normal)
    (out : List AffineTaggedMoments × List AffineTaggedMoments)
    (h : lownerAffineJointRead A = some out) :
    lownerAffineJointReference D A =
      some (out.1.map (decodeTaggedAffine D), out.2.map (decodeTaggedAffine D)) := by
  have h1 : Normal.ofList [1] ≠ (0 : Normal) := by decide
  exact readAffineJoint_sound D hD A.columns.length _ h1 1 A out h

private theorem readAffineJoint_pivot_nonzero (fuel : ℕ) (q : Normal) (hq : q ≠ 0)
    (A : LownerJointFrame Normal) (out : List AffineTaggedMoments × List AffineTaggedMoments)
    (h : readJoint affineFractionFreeStep tagAffineMoments fuel q A = some out) :
    (∀ v ∈ out.1, v.1 ≠ 0) ∧ (∀ v ∈ out.2, v.1 ≠ 0) := by
  induction fuel generalizing q A out with
  | zero =>
    rcases A with ⟨cs, rs⟩
    cases cs with
    | nil =>
      simp only [readJoint, List.isEmpty_nil, ite_true, Option.some.injEq] at h
      subst out
      simp [tagAffineMoments, hq]
    | cons c cs => simp [readJoint] at h
  | succ n ih =>
    rcases A with ⟨cs, rows⟩
    cases cs with
    | nil =>
      simp only [readJoint, Option.some.injEq] at h
      subst out
      simp [tagAffineMoments, hq]
    | cons c cs =>
      cases hp : choosePivot rows with
      | none =>
        have hs : ∃ next,
            readJoint affineFractionFreeStep tagAffineMoments n q
              ⟨cs, dropFirstColumn rows⟩ = some next ∧
            (tagAffineMoments q c :: next.1, next.2) = out := by
          simpa only [readJoint, hp, Option.bind_eq_some_iff, Option.some.injEq] using h
        obtain ⟨next, hn, rfl⟩ := hs
        obtain ⟨hc, hr⟩ := ih q hq _ next hn
        refine ⟨?_, hr⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hTail
        · exact hq
        · exact hc _ hTail
      | some p =>
        rcases p with ⟨pivot, rest⟩
        let z := pivot.entries.headD 0
        have hz : z ≠ 0 := choosePivot_nonzero hp
        have hs : ∃ next, updateFrame (affineFractionFreeStep q z) c cs pivot rest = some next ∧
            readJoint affineFractionFreeStep tagAffineMoments n z next = some out := by
          simpa only [readJoint, hp, z, Option.bind_eq_some_iff] using h
        obtain ⟨next, _, hn⟩ := hs
        exact ih z hz next out hn

theorem lownerAffineJointRead_pivot_nonzero (A : LownerJointFrame Normal)
    (out : List AffineTaggedMoments × List AffineTaggedMoments)
    (h : lownerAffineJointRead A = some out) :
    (∀ v ∈ out.1, v.1 ≠ 0) ∧ (∀ v ∈ out.2, v.1 ≠ 0) := by
  exact readAffineJoint_pivot_nonzero _ _ (by decide) A out h

#print axioms lownerAffineJointRead_sound
#print axioms lownerAffineJointRead_pivot_nonzero

end CatalanCore.Uniform.Content.Generic.UR
