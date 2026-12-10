module

public import CatalanCore.Uniform.Content.Machine.IntEval.NormIntegrate
public import CatalanCore.Uniform.Content.Machine.Assembly

/-! # The lookup-plus-fast-post combinator (generic)

`classIntegrateF` already takes any head compiler and tail emitter.  What a Beta-style fast
evaluator needs is the congruence layer: `integrateF` reads the head only through the rational
`guardedAffineValue .direct (guardedAffineEmit ..)`, so a head with the same value gives the same
`ClosedExpr`; a tail emitter equal to `GExpr.tailEmit` gives the same `ClosedExpr`.  The eval lemma
`classIntegrateF_eval_of_congr` is then `classIntegrateFC_eval` plus existence of the plain
`classIntegrateC` result, with the same value.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

open MeasureTheory Set Finset Filter

theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (es : List β), L.mapM f = some es → ∀ a ∈ L, ∃ e, f a = some e
  | [], es, h, a, ha => by simp at ha
  | b :: bs, es, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hb : f b with
    | none => simp [hb] at h
    | some x =>
      cases hr : bs.mapM f with
      | none => simp [hb, hr] at h
      | some ys =>
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨x, hb⟩
        · exact mapM_some_mem f bs ys hr a ha'

theorem mapM_congr_opt' {α β : Type} (f g : α → Option β) :
    ∀ (L : List α), (∀ a ∈ L, f a = g a) → L.mapM f = L.mapM g
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.mapM_cons, h a List.mem_cons_self,
      mapM_congr_opt' f g as (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem integrateF_congr_head (H1 H2 : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (E : GExpr) (X : ℚ)
    (h : ∀ U : ℚ, guardedAffineValue .direct (guardedAffineEmit (1 / U) X (H1 E X U)) =
      guardedAffineValue .direct (guardedAffineEmit (1 / U) X (H2 E X U))) :
    integrateF H1 T E X = integrateF H2 T E X := by
  unfold integrateF
  cases T E X with
  | none => rfl
  | some out =>
    obtain ⟨U, P, T'⟩ := out
    simp only [guardedIntegralValueF, h U]

theorem integrateF_congr_tail (H : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T1 T2 : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (E : GExpr) (X : ℚ)
    (h : T1 E X = T2 E X) : integrateF H T1 E X = integrateF H T2 E X := by
  unfold integrateF
  rw [h]

theorem integrateF_ne_none {H : GExpr → ℚ → ℚ → List GuardedAffineTerm}
    {T : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)} {E : GExpr} {X : ℚ} {e : ClosedExpr}
    (h : integrateF H T E X = some e) : T E X ≠ none := by
  unfold integrateF at h
  cases hT : T E X with
  | none => simp [hT] at h
  | some _ => simp

theorem classIntegrateF_congr (H1 H2 : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T1 T2 : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (M : ℕ) (E : ℕ → GExpr) (X : ℚ)
    (h : ∀ u ∈ unitResidues M, integrateF H1 T1 (E u) X = integrateF H2 T2 (E u) X) :
    classIntegrateF H1 T1 M E X = classIntegrateF H2 T2 M E X := by
  have e := mapM_congr_opt' (fun u => integrateF H1 T1 (E u) X)
    (fun u => integrateF H2 T2 (E u) X) (unitResidues M) h
  simp only [classIntegrateF]
  rw [e]

/-- **The combinator's eval lemma.** A head with the plain head's value and a tail equal to the plain
tail give a `classIntegrateF` result that has the value of the plain `classIntegrateC` result, which
exists. -/
theorem classIntegrateF_eval_of_congr
    (H : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm))
    (M : ℕ) [NeZero M] (E : ℕ → GExpr) {X : ℚ}
    (hWF : ∀ u < M, Nat.Coprime u M → (E u).WFCore X)
    (hH : ∀ u ∈ unitResidues M, ∀ U : ℚ,
      guardedAffineValue .direct (guardedAffineEmit (1 / U) X (H (E u) X U)) =
        guardedAffineValue .direct (guardedAffineEmit (1 / U) X (GExpr.compileHead (E u) X U)))
    (hT : ∀ u ∈ unitResidues M, T (E u) X = (E u).tailEmit X)
    {e' : ClosedExpr} (he : classIntegrateF H T M E X = some e') :
    ∃ e : ClosedExpr, classIntegrateC M E X = some e ∧ e.eval = e'.eval ∧ e'.WF := by
  have hc : classIntegrateF H T M E X = classIntegrateFC M E X := by
    unfold classIntegrateFC
    apply classIntegrateF_congr
    intro u hu
    rw [integrateF_congr_head H GExpr.compileHead T (E u) X (hH u hu),
      integrateF_congr_tail GExpr.compileHead T GExpr.tailEmit (E u) X (hT u hu)]
  rw [hc] at he
  obtain ⟨hv, hw⟩ := classIntegrateFC_eval M E hWF he
  have hne : ∀ u < M, Nat.Coprime u M → (E u).tailEmit X ≠ none := by
    intro u hlt hcop
    have hu : u ∈ unitResidues M := List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true hcop⟩
    unfold classIntegrateFC classIntegrateF at he
    cases hs : (unitResidues M).mapM (fun u => integrateF GExpr.compileHead GExpr.tailEmit (E u) X) with
    | none => simp [hs] at he
    | some es =>
      obtain ⟨x, hx⟩ := mapM_some_mem _ _ es hs u hu
      exact integrateF_ne_none hx
  obtain ⟨e, he2⟩ := Option.ne_none_iff_exists'.mp (classIntegrateC_success M E X hne)
  obtain ⟨hv2, -⟩ := classIntegrateC_eval M E hWF he2
  refine ⟨e, he2, ?_, hw⟩
  have : (e.eval : ℝ) = e'.eval := hv2.symm.trans hv
  exact this


/-- The class integrator at conductor `1`: one unit, `smul 1` and `add 0` made explicit. -/
theorem classIntegrateF_one (H : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (E : ℕ → GExpr) (X : ℚ) :
    classIntegrateF H T 1 E X = (integrateF H T (E 0) X).map fun e =>
      collapseN (ClosedExpr.smul (1 : ℚ) (e.add ⟨0, [], [], [], []⟩)) := by
  have hu : unitResidues 1 = [0] := by decide
  unfold classIntegrateF
  simp only [hu]
  cases h : integrateF H T (E 0) X with
  | none => simp [List.mapM_cons, h]
  | some e => simp [List.mapM_cons, h]

/-- `integrateF` at a successful tail: the head enters only through its value. -/
theorem integrateF_of_tail (H : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (E : GExpr) (X U P : ℚ)
    (tl : List RootTailTerm) (hT : T E X = some (U, P, tl)) (r : ℚ)
    (hr : guardedAffineValue .direct (guardedAffineEmit (1 / U) X (H E X U)) = r) :
    integrateF H T E X = some (collapseF ((⟨r, [], [], [], []⟩ : ClosedExpr).add
      (guardedTailValue P (guardedTailEmit U P tl)))) := by
  simp only [integrateF, hT, guardedIntegralValueF, hr]

#print axioms classIntegrateF_eval_of_congr
#print axioms classIntegrateF_one
#print axioms integrateF_of_tail

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm
