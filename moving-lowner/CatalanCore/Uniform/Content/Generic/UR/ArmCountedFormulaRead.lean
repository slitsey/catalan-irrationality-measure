module

public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
public import CatalanCore.Uniform.Content.Generic.UR.ArmFibreCandidate
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

/-- The actual counted window contributions of one live index. -/
def armIndexWindowCounts (a : LownerArmClass) (i : LownerFormulaIndex) : List LownerArmWindowCount :=
  i.groups.windows.map (fun w => armCountedWindowCount i w a.periods
    (a.heads.map LownerArmHead.label) a.prefixes)

/-- `first` names the first layer, `finite z` a restricted layer at a rational level and
`infinity` the restricted layer on the mass line, exactly as in the emitted candidate list. -/
def armIndexCandidateLevels (a : LownerArmClass) (i : LownerFormulaIndex) : List ArmCountedLevel :=
  let counts := armIndexWindowCounts a i
  .first :: (((0 :: counts.flatMap (fun w => w.columns.level.toList ++ w.rows.level.toList)).eraseDups.map
    ArmCountedLevel.finite) ++
    (if counts.any (fun c => c.columns.levelInf || c.rows.levelInf) then [ArmCountedLevel.infinity] else []))

def armCountedLayerWeight (level : ArmCountedLevel) (w : LownerArmWindowCount) : ℕ :=
  match level with
  | .first => w.columns.moments.length + w.rows.moments.length
  | .finite z => 2 * w.restricted z
  | .infinity => 2 * w.restrictedInf

def armCountedLayerForm (a : LownerArmClass) (i : LownerFormulaIndex) (level : ArmCountedLevel) : Form :=
  lownerArmWeighted (-2 * (1 + a.sigma)) (armIndexWindowCounts a i) (armCountedLayerWeight level)

private theorem armForm_foldRetains (seen xs : List Form) (f : Form)
    (h : f ∈ xs.foldl (fun fs e => if fs.any (lownerSameForm e) then fs else e :: fs) seen) :
    f ∈ seen ∨ f ∈ xs := by
  induction xs generalizing seen with
  | nil => exact Or.inl h
  | cons a xs ih =>
    simp only [List.foldl_cons] at h
    split at h
    · exact (ih _ h).imp_right (List.mem_cons_of_mem _)
    · rcases ih _ h with he | he
      · exact (List.mem_cons.mp he).elim (fun h => Or.inr (List.mem_cons.mpr (Or.inl h))) Or.inl
      · exact Or.inr (List.mem_cons_of_mem _ he)

private theorem armForm_foldNonempty (seen xs : List Form) (h : seen ≠ [] ∨ xs ≠ []) :
    xs.foldl (fun fs e => if fs.any (lownerSameForm e) then fs else e :: fs) seen ≠ [] := by
  induction xs generalizing seen with
  | nil => exact h.resolve_right (fun h => h rfl)
  | cons a xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i h
      have hn : seen ≠ [] := by
        intro he
        simp [he] at h
      exact ih _ (Or.inl hn)
    · exact ih _ (Or.inl (List.cons_ne_nil _ _))

/-- The maximum read by the exact expression is one of the actual
counted certificate levels, with its affine form preserved. -/
theorem armGIndex_counted_layer (a : LownerArmClass) (i : LownerFormulaIndex) (x : ℝ) :
    let forms := armGIndexForms (-2 * (1 + a.sigma)) i i.groups a.periods
      (a.heads.map LownerArmHead.label) a.prefixes
    ∃ level ∈ armIndexCandidateLevels a i,
      (armGMax forms).cont x =
        ((armCountedLayerForm a i level).u : ℝ) + ((armCountedLayerForm a i level).v : ℝ) * x := by
  dsimp only
  let forms := armGIndexForms (-2 * (1 + a.sigma)) i i.groups a.periods
    (a.heads.map LownerArmHead.label) a.prefixes
  let levels := (0 :: (armIndexWindowCounts a i).flatMap
    (fun w => w.columns.level.toList ++ w.rows.level.toList)).eraseDups
  let infinity : List Form :=
    if (armIndexWindowCounts a i).any (fun c => c.columns.levelInf || c.rows.levelInf)
      then [armCountedLayerForm a i .infinity] else []
  let candidates := armCountedLayerForm a i .first ::
    (levels.map (fun z => armCountedLayerForm a i (.finite z)) ++ infinity)
  have hForms : forms =
      (candidates.foldl (fun fs e => if fs.any (lownerSameForm e) then fs else e :: fs) []).reverse := by
    unfold forms armGIndexForms
    rw [lownerArmCandidateForms]
    rfl
  have hNon : forms ≠ [] := by
    rw [hForms]
    intro h
    have hh := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_nil] at hh
    exact armForm_foldNonempty [] candidates (Or.inr (List.cons_ne_nil _ _)) hh
  obtain ⟨f, hf, _, hval⟩ := armWinnerLaw_max forms hNon x
  have hf' : f.2 ∈ forms :=
    List.mem_of_getElem? ((armOrderedForms_mem forms f.1 f.2).mp (by simpa using hf))
  rw [hForms] at hf'
  have hIn : f.2 ∈ candidates :=
    (armForm_foldRetains [] candidates f.2 (List.mem_reverse.mp hf')).resolve_left (by simp)
  rcases List.mem_cons.mp hIn with h0 | hMore
  · exact ⟨.first, List.mem_cons_self, hval.trans (congrArg (fun k => armFormAt k x) h0)⟩
  · rcases List.mem_append.mp hMore with hF | hI
    · obtain ⟨z, hz, he⟩ := List.mem_map.mp hF
      exact ⟨.finite z, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)),
        hval.trans (congrArg (fun k => armFormAt k x) he.symm)⟩
    · have hc : (armIndexWindowCounts a i).any (fun c => c.columns.levelInf || c.rows.levelInf) = true := by
        by_contra hc
        simp [infinity, hc] at hI
      have he : f.2 = armCountedLayerForm a i .infinity := by
        simpa [infinity, hc] using hI
      exact ⟨.infinity, List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hc])),
        hval.trans (congrArg (fun k => armFormAt k x) he)⟩

private theorem armCounted_form_eval_fold (cs : List LownerArmWindowCount)
    (count : LownerArmWindowCount → ℕ) (b : Form) (x : ℚ) :
    (cs.foldl (fun (total : Form) c =>
      ⟨total.u + (count c : ℚ) * c.weight.u, total.v + (count c : ℚ) * c.weight.v⟩) b).eval x =
      b.eval x + (cs.map fun c => (count c : ℚ) * c.weight.eval x).sum := by
  induction cs generalizing b with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, Form.eval]
    ring

/-- The candidate's affine evaluation is its unchanged signed debit plus
the sum of the actual counted width times the rational score. -/
theorem armCountedLayerForm_eval (a : LownerArmClass) (i : LownerFormulaIndex)
    (level : ArmCountedLevel) (x : ℚ) :
    (armCountedLayerForm a i level).eval x =
      -2 * (1 + a.sigma) + ((armIndexWindowCounts a i).map
        (fun c => (armCountedLayerWeight level c : ℚ) * c.weight.eval x)).sum := by
  unfold armCountedLayerForm lownerArmWeighted
  rw [armCounted_form_eval_fold]
  simp [Form.eval]

#print axioms armGIndex_counted_layer
#print axioms armCountedLayerForm_eval

end CatalanCore.Uniform.Content.Generic.UR
