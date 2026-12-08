module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

private abbrev ModeTerms := List GuardedAffineInterval
private abbrev ScoredMode := ℚ × ModeTerms

private def scoreMode (terms : ModeTerms) : ScoredMode :=
  (guardedAffineValue .direct terms, terms)

private def chooseMode (best next : ScoredMode) : ScoredMode :=
  if next.1 < best.1 then next else best

private theorem chooseMode_bounds (best next : ScoredMode) :
    (chooseMode best next).1 ≤ best.1 ∧ (chooseMode best next).1 ≤ next.1 ∧
      chooseMode best next ∈ [best, next] := by
  unfold chooseMode
  split
  · next h => simp [h.le]
  · next h => simp [le_of_not_gt h]

private theorem scanMode_bounds (best : ScoredMode) (xs : List ScoredMode) :
    let out := xs.foldl chooseMode best
    out.1 ≤ best.1 ∧ (∀ p ∈ xs, out.1 ≤ p.1) ∧ out ∈ best :: xs := by
  induction xs generalizing best with
  | nil => simp
  | cons next xs ih =>
    let seed := chooseMode best next
    obtain ⟨hbest, hall, hmem⟩ := ih seed
    obtain ⟨hsBest, hsNext, hsMem⟩ := chooseMode_bounds best next
    refine ⟨hbest.trans hsBest, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hbest.trans hsNext
      · exact hall p hp
    · rcases List.mem_cons.mp hmem with h | h
      · change xs.foldl chooseMode seed ∈ best :: next :: xs
        rw [h]
        simpa [seed] using (show seed ∈ best :: next :: xs from by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsMem
          rcases hsMem with hs | hs
          · exact List.mem_cons.mpr (Or.inl hs)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl hs))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

private def chooseTerms (xs : List ModeTerms) : ModeTerms :=
  match xs with
  | [] => []
  | [t] => t
  | t :: ts => ((ts.map scoreMode).foldl chooseMode (scoreMode t)).2

private theorem arm_chosen_terms_le (xs : List ModeTerms) (m : ModeTerms) (hm : m ∈ xs) :
    guardedAffineValue .direct (chooseTerms xs) ≤ guardedAffineValue .direct m := by
  cases xs with
  | nil => simp at hm
  | cons t xs =>
    cases xs with
    | nil =>
      have h := List.mem_singleton.mp hm
      subst m
      exact le_rfl
    | cons a xs =>
      let candidates := (a :: xs).map scoreMode
      let out := candidates.foldl chooseMode (scoreMode t)
      obtain ⟨hFirst, hOther, hOut⟩ := scanMode_bounds (scoreMode t) candidates
      have hScore : guardedAffineValue .direct out.2 = out.1 := by
        rcases List.mem_cons.mp hOut with h | h
        · change out = scoreMode t at h
          rw [h]
          rfl
        · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
          change scoreMode v = out at hv
          rw [← hv]
          rfl
      change guardedAffineValue .direct out.2 ≤ _
      rw [hScore]
      rcases List.mem_cons.mp hm with rfl | h
      · exact hFirst
      · exact hOther (scoreMode m) (List.mem_map.mpr ⟨m, h, rfl⟩)

/-- The public signed value lies below the value of every mode. -/
theorem armLambdaFormula_le_mode (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) {e : ClosedExpr}
    (he : armLambdaFormula D = some e) :
    e.eval ≤ (guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) := by
  have hExpr := Option.some.inj (by simpa only [armLambdaFormula, if_pos hD] using he)
  subst e
  have hm : translatedArmModeTerms D M ∈ D.modes.map (translatedArmModeTerms D) :=
    List.mem_map.mpr ⟨M, hM, rfl⟩
  have h := arm_chosen_terms_le _ _ hm
  have hv : guardedAffineValue .direct (armLambdaTerms D) ≤
      guardedAffineValue .direct (translatedArmModeTerms D M) := by
    unfold armLambdaTerms
    exact h
  simpa [ClosedExpr.eval, ClosedExpr.evalTerms] using (Rat.cast_le.mpr hv : (_ : ℝ) ≤ _)

#print axioms armLambdaFormula_le_mode

end CatalanCore.Uniform.Content.Generic.UR
