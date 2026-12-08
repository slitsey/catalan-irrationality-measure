module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMomentsKernel
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMomentsKernel
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Plane symbolic read, N4: the integer-polynomial affine joint read, decoded into any field
through an injective ring hom (field copy of `lownerAffineJointRead_sound`), and the field copy
of `au_border_frame` (the frame of a rectangular joint frame is the joint frame of its core
and bottom rows).  The auxiliary `pf_` lemmas are copies of private lemmas of
`TranslatedAffineTemplateUniform/Windows`. -/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open LownerAffinePoly

/-! ### Lemma F -/

section Read

variable {L : Type} [Field L] [DecidableEq L] (φ : Polynomial ℤ →+* L)

private noncomputable def pf_raw (a : Normal) : L := φ a.poly

private noncomputable def pf_dec (q a : Normal) : L := pf_raw φ a / pf_raw φ q

private noncomputable def pf_decTagged (v : AffineTaggedMoments) : L × L :=
  pairMap (pf_dec φ v.1) v.2

private theorem pf_raw_eq_zero (hφ : Function.Injective φ) (a : Normal) :
    pf_raw φ a = 0 ↔ a = 0 := by
  rw [pf_raw, map_eq_zero_iff _ hφ]
  exact Normal.poly_eq_zero_iff a

private theorem pf_dec_zero (q : Normal) : pf_dec φ q 0 = 0 := by simp [pf_dec, pf_raw]

private theorem pf_dec_eq_zero (hφ : Function.Injective φ) {q : Normal} (hq : q ≠ 0)
    (a : Normal) : pf_dec φ q a = 0 ↔ a = 0 := by
  simp [pf_dec, div_eq_zero_iff, pf_raw_eq_zero φ hφ, hq]

private theorem pf_decoded_step (hφ : Function.Injective φ)
    {q p b a d v : Normal} (hq : q ≠ 0) (hp : p ≠ 0)
    (h : affineFractionFreeStep q p b a d = some v) (r : L) :
    lownerJointRationalStepField r (pf_dec φ q p) (pf_dec φ q b)
      (pf_dec φ q a) (pf_dec φ q d) = some (pf_dec φ p v) := by
  have hq' : pf_raw φ q ≠ 0 := (pf_raw_eq_zero φ hφ q).not.mpr hq
  have hp' : pf_raw φ p ≠ 0 := (pf_raw_eq_zero φ hφ p).not.mpr hp
  have hh := affineFractionFreeStep_poly h
  have hvalue : pf_raw φ p * pf_raw φ b - pf_raw φ a * pf_raw φ d =
      pf_raw φ q * pf_raw φ v := by
    simpa only [pf_raw, map_sub, map_mul] using congrArg φ hh
  simp only [lownerJointRationalStepField, pf_dec, Option.some.injEq]
  calc
    pf_raw φ b / pf_raw φ q -
      pf_raw φ a / pf_raw φ q * (pf_raw φ d / pf_raw φ q) / (pf_raw φ p / pf_raw φ q) =
        (pf_raw φ p * pf_raw φ b - pf_raw φ a * pf_raw φ d) / (pf_raw φ q * pf_raw φ p) := by
      field_simp
    _ = pf_raw φ v / pf_raw φ p := by
      rw [hvalue]
      field_simp

private theorem pf_readAffineJoint_sound (hφ : Function.Injective φ)
    (fuel : ℕ) (q : Normal) (hq : q ≠ 0) (rq : L)
    (A : LownerJointFrame Normal)
    (out : List AffineTaggedMoments × List AffineTaggedMoments)
    (h : readJoint affineFractionFreeStep tagAffineMoments fuel q A = some out) :
    readJoint lownerJointRationalStepField (fun _ v => v) fuel rq (A.mapValues (pf_dec φ q)) =
      some (out.1.map (pf_decTagged φ), out.2.map (pf_decTagged φ)) := by
  induction fuel generalizing q rq A out with
  | zero =>
    cases A with
    | mk cs rows =>
      cases cs with
      | nil =>
        simp only [readJoint, List.isEmpty_nil, ite_true, Option.some.injEq] at h
        subst out
        simp [readJoint, LownerJointFrame.mapValues, LownerJointRow.mapValues, List.map_map,
          Function.comp_def, pf_decTagged, tagAffineMoments]
      | cons c cs => simp [readJoint] at h
  | succ n ih =>
    rcases A with ⟨cs, rows⟩
    cases cs with
    | nil =>
      simp only [readJoint, Option.some.injEq] at h
      subst out
      simp [readJoint, LownerJointFrame.mapValues, LownerJointRow.mapValues, List.map_map,
        Function.comp_def, pf_decTagged, tagAffineMoments]
    | cons c cs =>
      have hP := choosePivot_map (pf_dec φ q) (pf_dec_zero φ q)
        (pf_dec_eq_zero φ hφ hq) rows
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
          Option.map_none, hi, Option.bind_some, pf_decTagged, tagAffineMoments]
      | some p =>
        rcases p with ⟨pivot, rest⟩
        let z := pivot.entries.headD 0
        have hz : z ≠ 0 := choosePivot_nonzero hp
        have hs : ∃ next, updateFrame (affineFractionFreeStep q z) c cs pivot rest = some next ∧
            readJoint affineFractionFreeStep tagAffineMoments n z next = some out := by
          simpa only [readJoint, hp, z, Option.bind_eq_some_iff] using h
        obtain ⟨next, hw, hn⟩ := hs
        have hr := updateFrame_map (pf_dec φ q) (pf_dec φ z) (pf_dec_zero φ q)
          (affineFractionFreeStep q z) (lownerJointRationalStepField rq (pf_dec φ q z))
          (fun _ _ _ _ h => pf_decoded_step φ hφ hq hz h rq) c cs pivot rest hw
        have hi := ih z hz (pf_dec φ q z) next out hn
        simp only [readJoint, LownerJointFrame.mapValues, List.map_cons, hP, hp,
          Option.map_some, LownerJointRow.mapValues, headD_map_zero _ (pf_dec_zero φ q)]
        change (updateFrame (lownerJointRationalStepField rq (pf_dec φ q z))
          (pairMap (pf_dec φ q) c)
          (cs.map (pairMap (pf_dec φ q))) (pivot.mapValues (pf_dec φ q))
          (rest.map (LownerJointRow.mapValues (pf_dec φ q)))).bind _ = _
        rw [hr, Option.bind_some]
        exact hi

private theorem pf_poly_one : (Normal.ofList [1]).poly = 1 := by
  simp [LownerAffinePoly.denote]

theorem lownerAffineJointRead_sound_hom
    (hφ : Function.Injective φ)
    (A : LownerJointFrame Normal) (out : List AffineTaggedMoments × List AffineTaggedMoments)
    (h : lownerAffineJointRead A = some out) :
    lownerJointMomentsReferenceField (A.mapValues (fun a => φ a.poly)) =
      some (out.1.map (fun t => (φ t.2.1.poly / φ t.1.poly, φ t.2.2.poly / φ t.1.poly)),
            out.2.map (fun t => (φ t.2.1.poly / φ t.1.poly, φ t.2.2.poly / φ t.1.poly))) := by
  have h1 : Normal.ofList [1] ≠ (0 : Normal) := by decide
  have hs := pf_readAffineJoint_sound φ hφ A.columns.length _ h1 1 A out h
  have hmap : A.mapValues (pf_dec φ (Normal.ofList [1])) = A.mapValues (fun a => φ a.poly) := by
    congr 1
    funext a
    simp only [pf_dec, pf_raw, pf_poly_one, map_one, div_one]
  rw [hmap] at hs
  have hlen : (A.mapValues (fun a => φ a.poly)).columns.length = A.columns.length := by
    simp [LownerJointFrame.mapValues]
  unfold lownerJointMomentsReferenceField
  rw [hlen]
  exact hs

end Read

/-! ### Field copy of `au_border_frame` -/

private theorem pf_ofFn_getD_map {α β : Type*} (xs : List α) (n : ℕ)
    (hn : xs.length = n) (f : α → β) (z : α) :
    List.ofFn (fun i : Fin n => f (xs[i.val]?.getD z)) = xs.map f := by
  subst n
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hb : k < xs.length := by simpa using hk'
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hb, Option.getD_some]

private theorem pf_core_entry (F : LownerJointFrame Normal)
    (i : Fin F.rows.length) (j : Fin F.columns.length) :
    au_core (au_border F) i j = au_poly (((F.rows.get i).entries[j.val]?).getD 0) := by
  simp [au_core, au_border, i.isLt, j.isLt]

private theorem pf_col_mass (F : LownerJointFrame Normal) (j : Fin F.columns.length) :
    au_bottomMass (au_border F) j = au_poly (F.columns.get j).1 := by
  simp [au_bottomMass, au_border, j.isLt]
private theorem pf_col_value (F : LownerJointFrame Normal) (j : Fin F.columns.length) :
    au_bottomValue (au_border F) j = au_poly (F.columns.get j).2 := by
  simp [au_bottomValue, au_border, j.isLt]
private theorem pf_row_mass (F : LownerJointFrame Normal) (i : Fin F.rows.length) :
    au_bottomMass (au_border F).transpose i = au_poly (F.rows.get i).load.1 := by
  simp [au_bottomMass, au_border, i.isLt]
private theorem pf_row_value (F : LownerJointFrame Normal) (i : Fin F.rows.length) :
    au_bottomValue (au_border F).transpose i = au_poly (F.rows.get i).load.2 := by
  simp [au_bottomValue, au_border, i.isLt]

theorem planeBorderFrame_field {K : Type} [Field K] [DecidableEq K]
    (ι : Polynomial ℚ →+* K) (F : LownerJointFrame Normal)
    (hWF : ∀ row ∈ F.rows, row.entries.length = F.columns.length) :
    lownerJointFrameOfMatrixField
      ((au_core (au_border F)).map ι)
      (fun i => (ι (au_bottomMass (au_border F).transpose i),
        ι (au_bottomValue (au_border F).transpose i)))
      (fun j => (ι (au_bottomMass (au_border F) j),
        ι (au_bottomValue (au_border F) j))) =
    F.mapValues (fun p => ι (au_poly p)) := by
  unfold lownerJointFrameOfMatrixField LownerJointFrame.mapValues
  dsimp only [pairMap]
  apply congrArg₂ LownerJointFrame.mk
  · change (List.ofFn fun j =>
      (ι (au_bottomMass (au_border F) j), ι (au_bottomValue (au_border F) j))) =
      F.columns.map (fun p => (ι (au_poly p.1), ι (au_poly p.2)))
    have he := pf_ofFn_getD_map F.columns F.columns.length rfl
      (fun p : Normal × Normal => (ι (au_poly p.1), ι (au_poly p.2))) (0, 0)
    rw [← he]
    congr 1
    funext j
    rw [pf_col_mass, pf_col_value]
    rw [List.getElem?_eq_getElem j.isLt]
    rfl
  · have he := pf_ofFn_getD_map F.rows F.rows.length rfl
      (LownerJointRow.mapValues (fun p => ι (au_poly p))) ⟨(0, 0), []⟩
    rw [← he]
    congr 1
    funext i
    rw [pf_row_mass, pf_row_value, List.getElem?_eq_getElem i.isLt]
    dsimp only [Option.getD_some, LownerJointRow.mapValues, pairMap]
    apply congrArg₂ LownerJointRow.mk rfl
    have hw := hWF (F.rows.get i) (List.get_mem _ _)
    have hd := pf_ofFn_getD_map (F.rows.get i).entries F.columns.length hw
      (fun p => ι (au_poly p)) 0
    convert hd using 1
    congr 1
    funext j
    simp only [Matrix.map_apply, pf_core_entry]

#print axioms lownerAffineJointRead_sound_hom
#print axioms planeBorderFrame_field

end CatalanCore.Uniform.Content.Generic.UR
