module

public import CatalanCore.Uniform.Content.Machine.IntEval.NormPsi

/-! # Fast ClosedExpr normalisation, N2: `normF`

`normF e` has the same value and the same well-formedness as `e.norm` (`eval_normF`,
`normF_wf`).  It is not the same list: `norm` keeps insertion order, `normF` returns distinct
keys in key order.  It falls back to `e.norm` when some argument is not positive (a Bool test), so
the theorems hold for every `e`, as `eval_norm` does.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

/-- The argument of an atom is positive. -/
def posB (t : ℚ × ℚ) : Bool := decide (0 < t.1.num)

theorem posB_pos {t : ℚ × ℚ} (h : posB t = true) : 0 < t.1 :=
  Rat.num_pos.mp (of_decide_eq_true h)

/-- All psi, psi1 and logGamma arguments are positive. -/
def allPosB (e : ClosedExpr) : Bool :=
  e.psi.all posB && e.psi1.all posB && e.logGamma.all posB

/-- The fast `ClosedExpr.norm`: sort and merge instead of a list scan. -/
def normF (e : ClosedExpr) : ClosedExpr :=
  if allPosB e then
    let p := normPsiF e.psi
    { rat := e.rat + p.1
      logs := mergeN e.logs
      psi := p.2
      psi1 := mergeQ e.psi1
      logGamma := mergeQ e.logGamma }
  else e.norm

theorem allPosB_spec {e : ClosedExpr} (h : allPosB e = true) :
    (∀ t ∈ e.psi, 0 < t.1) ∧ (∀ t ∈ e.psi1, 0 < t.1) ∧ (∀ t ∈ e.logGamma, 0 < t.1) := by
  simp only [allPosB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨fun t ht => posB_pos (h1 t ht), fun t ht => posB_pos (h2 t ht),
    fun t ht => posB_pos (h3 t ht)⟩

theorem eval_normF (e : ClosedExpr) : (normF e).eval = e.eval := by
  unfold normF
  by_cases h : allPosB e = true
  · rw [if_pos h]
    obtain ⟨hp, hp1, hg⟩ := allPosB_spec h
    have h1 := normPsiF_eval e.psi hp
    simp only [ClosedExpr.eval, Rat.cast_add]
    rw [mergeN_eval, mergeQ_eval _ _ hp1, mergeQ_eval _ _ hg]
    linear_combination h1
  · rw [if_neg h]
    exact ClosedExpr.eval_norm e

theorem normF_wf {e : ClosedExpr} (he : e.WF) : (normF e).WF := by
  unfold normF
  by_cases h : allPosB e = true
  · rw [if_pos h]
    exact ⟨mergeN_pos _ he.1, normPsiF_pos _ he.2.1, mergeQ_pos _ he.2.2.1,
      mergeQ_pos _ he.2.2.2⟩
  · rw [if_neg h]
    exact ClosedExpr.norm_wf he

/-- Staged form for literal checks: each of the five fields of `normF e` in its own
declaration (`normPsiF e.psi`, `mergeN e.logs`, `mergeQ e.psi1`, `mergeQ e.logGamma`). -/
theorem normF_eq_of {e : ClosedExpr} (h : allPosB e = true) {r : ℚ} {ps : List (ℚ × ℚ)}
    {ls : List (ℕ × ℚ)} {p1 lg : List (ℚ × ℚ)} (h1 : normPsiF e.psi = (r, ps))
    (h2 : mergeN e.logs = ls) (h3 : mergeQ e.psi1 = p1) (h4 : mergeQ e.logGamma = lg) :
    normF e = ⟨e.rat + r, ls, ps, p1, lg⟩ := by
  unfold normF
  rw [if_pos h]
  simp only [h1, h2, h3, h4]

#print axioms eval_normF
#print axioms normF_wf

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm
