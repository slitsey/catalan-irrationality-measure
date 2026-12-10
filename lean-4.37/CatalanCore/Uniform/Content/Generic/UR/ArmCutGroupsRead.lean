module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

private theorem armSameForm_iff (f g : Form) : lownerSameForm f g = true ↔ f = g := by
  cases f
  cases g
  simp [lownerSameForm, Bool.and_eq_true]

private def armGroupHas (gs : List LownerCutGroup) (l : ℕ) (f : Form) : Prop :=
  ∃ g ∈ gs, g.form = f ∧ l ∈ g.labels

private theorem armGroup_insert_form (f : Form) (l : ℕ) (gs : List LownerCutGroup) (q : Form) :
    q ∈ (lownerInsertCut f l gs).map LownerCutGroup.form ↔
      q = f ∨ q ∈ gs.map LownerCutGroup.form := by
  induction gs with
  | nil => simp [lownerInsertCut]
  | cons g gs ih =>
    by_cases he : lownerSameForm f g.form = true
    · have hEq := (armSameForm_iff _ _).mp he
      rw [lownerInsertCut, ite_eq_left he]
      simp [hEq]
    · simp only [lownerInsertCut, ite_eq_right he, List.map_cons, List.mem_cons, ih]
      tauto

private theorem armGroup_insert_label (f : Form) (l : ℕ) (gs : List LownerCutGroup)
    (k : ℕ) (q : Form) :
    armGroupHas (lownerInsertCut f l gs) k q ↔ (k = l ∧ q = f) ∨ armGroupHas gs k q := by
  induction gs with
  | nil =>
    simp [lownerInsertCut, armGroupHas, eq_comm, and_comm]
  | cons g gs ih =>
    have hCons (a : LownerCutGroup) (as : List LownerCutGroup) :
        armGroupHas (a :: as) k q ↔ (a.form = q ∧ k ∈ a.labels) ∨ armGroupHas as k q := by
      unfold armGroupHas
      simp only [List.mem_cons]
      constructor
      · rintro ⟨t, rfl | ht, ht'⟩
        · exact Or.inl ht'
        · exact Or.inr ⟨t, ht, ht'⟩
      · rintro (ht | ⟨t, ht, he⟩)
        · exact ⟨a, Or.inl rfl, ht⟩
        · exact ⟨t, Or.inr ht, he⟩
    by_cases he : lownerSameForm f g.form = true
    · have hEq := (armSameForm_iff _ _).mp he
      rw [lownerInsertCut, ite_eq_left he]
      simp only [hCons, List.mem_cons, hEq, eq_comm]
      tauto
    · simp only [lownerInsertCut, ite_eq_right he, hCons, ih]
      tauto

private theorem armGroup_insert_nodup (f : Form) (l : ℕ) (gs : List LownerCutGroup)
    (h : (gs.map LownerCutGroup.form).Nodup) :
    ((lownerInsertCut f l gs).map LownerCutGroup.form).Nodup := by
  induction gs with
  | nil => simp [lownerInsertCut]
  | cons g gs ih =>
    by_cases he : lownerSameForm f g.form = true
    · simpa only [lownerInsertCut, ite_eq_left he, List.map_cons] using h
    · simp only [lownerInsertCut, ite_eq_right he, List.map_cons, List.nodup_cons] at h ⊢
      refine ⟨?_, ih h.2⟩
      rw [armGroup_insert_form]
      exact fun hbad => hbad.elim
        (fun hg => he ((armSameForm_iff _ _).mpr hg.symm)) h.1

private theorem armGroup_fold (cuts : List (ℕ × Form)) (gs : List LownerCutGroup)
    (h : (gs.map LownerCutGroup.form).Nodup) (l : ℕ) (f : Form) :
    let out := cuts.foldl (fun groups (label, form) => lownerInsertCut form label groups) gs
    (out.map LownerCutGroup.form).Nodup ∧
      (armGroupHas out l f ↔ (l, f) ∈ cuts ∨ armGroupHas gs l f) := by
  induction cuts generalizing gs with
  | nil => simp [h]
  | cons cut cuts ih =>
    obtain ⟨k, q⟩ := cut
    have hh := ih (lownerInsertCut q k gs) (armGroup_insert_nodup q k gs h)
    dsimp only [List.foldl_cons]
    refine ⟨hh.1, ?_⟩
    rw [hh.2, armGroup_insert_label]
    simp only [List.mem_cons, Prod.mk.injEq]
    tauto

private theorem armGroup_fold_form (cuts : List (ℕ × Form)) (gs : List LownerCutGroup)
    (f : Form) :
    f ∈ (cuts.foldl (fun groups (label, form) => lownerInsertCut form label groups) gs).map
      LownerCutGroup.form ↔
      (∃ l, (l, f) ∈ cuts) ∨ f ∈ gs.map LownerCutGroup.form := by
  induction cuts generalizing gs with
  | nil => simp
  | cons cut cuts ih =>
    obtain ⟨l, q⟩ := cut
    rw [List.foldl_cons, ih, armGroup_insert_form]
    constructor
    · rintro (⟨k, hk⟩ | he | hm)
      · exact Or.inl ⟨k, List.mem_cons_of_mem _ hk⟩
      · subst q
        exact Or.inl ⟨l, List.mem_cons_self⟩
      · exact Or.inr hm
    · rintro (⟨k, hk⟩ | hm)
      · rcases List.mem_cons.mp hk with he | hmem
        · exact Or.inr (Or.inl (Prod.mk.inj he).2)
        · exact Or.inl ⟨k, hmem⟩
      · exact Or.inr (Or.inr hm)

private theorem armGroup_form_unique (gs : List LownerCutGroup)
    (h : (gs.map LownerCutGroup.form).Nodup) {a b : LownerCutGroup}
    (ha : a ∈ gs) (hb : b ∈ gs) (he : a.form = b.form) : a = b := by
  induction gs with
  | nil => simp at ha
  | cons g gs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with heA | hsA
    · rcases List.mem_cons.mp hb with heB | hsB
      · exact heA.trans heB.symm
      · exact False.elim (h.1 (List.mem_map.mpr
          ⟨b, hsB, he.symm.trans (congrArg LownerCutGroup.form heA)⟩))
    · rcases List.mem_cons.mp hb with heB | hsB
      · exact False.elim (h.1 (List.mem_map.mpr
          ⟨a, hsA, he.trans (congrArg LownerCutGroup.form heB)⟩))
      · exact ih h.2 hsA hsB

private theorem armGroup_find (gs : List LownerCutGroup)
    (hs : (gs.map LownerCutGroup.form).Nodup) (f : Form) (l : ℕ) :
    l ∈ ((gs.find? fun g => lownerSameForm f g.form).map LownerCutGroup.labels).getD [] ↔
      armGroupHas gs l f := by
  cases h : gs.find? (fun g => lownerSameForm f g.form) with
  | none =>
    simp only [Option.map_none, Option.getD_none, List.not_mem_nil, false_iff]
    rintro ⟨g, hg, he, _⟩
    have hx := List.find?_eq_none.mp h g hg
    exact hx ((armSameForm_iff _ _).mpr he.symm)
  | some g =>
    have hg := List.mem_of_find?_eq_some h
    have hp : lownerSameForm f g.form = true :=
      List.find?_some (p := fun a : LownerCutGroup => lownerSameForm f a.form) h
    have he : g.form = f := ((armSameForm_iff _ _).mp hp).symm
    simp only [Option.map_some, Option.getD_some]
    constructor
    · exact fun h => ⟨g, hg, he, h⟩
    · rintro ⟨b, hb, hEq, hm⟩
      have hgb := armGroup_form_unique gs hs hb hg (hEq.trans he.symm)
      rwa [← hgb]

/-- Merging equal forms leaves pairwise distinct forms in the interior. -/
theorem armCutGroups_interior_nodup (cuts : List (ℕ × Form)) :
    ((lownerGroupCuts cuts).interior.map LownerCutGroup.form).Nodup := by
  have h := (armGroup_fold cuts [] (by simp) 0 lownerBottomForm).1
  unfold lownerGroupCuts
  exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h

/-- An interior group has a source form and is distinct from both fixed
boundary forms. -/
theorem armCutGroups_interior_form (cuts : List (ℕ × Form)) (g : LownerCutGroup)
    (hg : g ∈ (lownerGroupCuts cuts).interior) :
    (∃ l, (l, g.form) ∈ cuts) ∧ g.form ≠ lownerBottomForm ∧ g.form ≠ lownerTopForm := by
  rw [lownerGroupCuts] at hg
  obtain ⟨hm, hb⟩ := List.mem_filter.mp hg
  have hs := (armGroup_fold_form cuts [] g.form).mp
    (List.mem_map.mpr ⟨g, hm, rfl⟩)
  have hl : ∃ l, (l, g.form) ∈ cuts := by simpa using hs
  refine ⟨hl, ?_, ?_⟩
  · intro he
    simp [(armSameForm_iff _ _).mpr he] at hb
  · intro he
    simp [(armSameForm_iff _ _).mpr he] at hb

/-- The boundary groups and the interior preserve the exact association of
every source label to its folded form. -/
theorem armCutGroups_label (cuts : List (ℕ × Form)) (l : ℕ) (f : Form) :
    let groups := lownerGroupCuts cuts
    (l, f) ∈ cuts ↔
      ∃ g ∈ groups.bottom :: groups.interior ++ [groups.top], g.form = f ∧ l ∈ g.labels := by
  let gs := cuts.foldl (fun groups (label, form) => lownerInsertCut form label groups) []
  have h := armGroup_fold cuts [] (by simp) l f
  change (gs.map LownerCutGroup.form).Nodup ∧ _ at h
  have hlabel : (l, f) ∈ cuts ↔ armGroupHas gs l f := by
    simpa only [armGroupHas, List.not_mem_nil, false_and, exists_false, or_false] using h.2.symm
  rw [hlabel]
  rw [lownerGroupCuts]
  change armGroupHas gs l f ↔
    armGroupHas (⟨lownerBottomForm, ((gs.find? fun g => lownerSameForm lownerBottomForm g.form).map
      LownerCutGroup.labels).getD []⟩ ::
      gs.filter (fun g => !(lownerSameForm g.form lownerBottomForm ||
        lownerSameForm g.form lownerTopForm)) ++
      [⟨lownerTopForm, ((gs.find? fun g => lownerSameForm lownerTopForm g.form).map
        LownerCutGroup.labels).getD []⟩]) l f
  constructor
  · rintro ⟨g, hg, rfl, hl⟩
    by_cases hb : g.form = lownerBottomForm
    · refine ⟨_, List.mem_cons_self, hb.symm, ?_⟩
      exact (armGroup_find gs h.1 lownerBottomForm l).mpr ⟨g, hg, hb, hl⟩
    · by_cases ht : g.form = lownerTopForm
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self)), ht.symm, ?_⟩
        exact (armGroup_find gs h.1 lownerTopForm l).mpr ⟨g, hg, ht, hl⟩
      · have hb' : lownerSameForm g.form lownerBottomForm = false :=
          Bool.eq_false_iff.mpr (fun he => hb ((armSameForm_iff _ _).mp he))
        have ht' : lownerSameForm g.form lownerTopForm = false :=
          Bool.eq_false_iff.mpr (fun he => ht ((armSameForm_iff _ _).mp he))
        refine ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hg, ?_⟩)), rfl, hl⟩
        simp [hb', ht']
  · rintro ⟨g, hg, he, hl⟩
    rcases List.mem_cons.mp hg with rfl | hm
    · subst f
      exact (armGroup_find gs h.1 _ l).mp hl
    · rcases List.mem_append.mp hm with hi | ht
      · exact ⟨g, (List.mem_filter.mp hi).1, he, hl⟩
      · have he' := List.mem_singleton.mp ht
        subst g
        subst f
        exact (armGroup_find gs h.1 _ l).mp hl

#print axioms armCutGroups_interior_nodup
#print axioms armCutGroups_interior_form
#print axioms armCutGroups_label

end CatalanCore.Uniform.Content.Generic.UR
