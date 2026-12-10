module

public import CatalanCore.Uniform.Content.Machine.IntEval.NormCollapse
public import CatalanCore.Uniform.Content.Machine.IntEval.IntIntegrate
import all CatalanCore.Uniform.Content.Machine.Integrate
import all CatalanCore.Uniform.Content.Machine.ClassIntegrate

/-! # Fast ClosedExpr normalisation, N4: the integrator with the fast post stage

`classIntegrateF` is `classIntegrate` with `guardedIntegralValue`'s `.norm.collapseDigammaGrids`
replaced by `collapseF` (`normF`, then `collapseN`), and `classIntegrate`'s `collapseDigammaGrids`
replaced by `collapseN` (its summands are already normalised).
The two have the same value and well-formedness, which is all the consumers read:
`classIntegrateFC_eval` has the statement of `classIntegrateC_eval`, and `rootContentF` has the
statement of `ConstructionType.root_contentC` with `classIntegrateFC`.  A root's kernel check
evaluates `classIntegrateIN D` (integer head and tail, fast post stage), rewrites it to
`classIntegrateFC` by `classIntegrateIN_eq`, and concludes with `rootContentF`.  The list inside the
result differs from `classIntegrateC`'s (distinct keys in key order, not insertion order).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

open MeasureTheory Set Finset Filter
open scoped Topology

/-- `guardedIntegralValue` with the fast post stage. -/
def guardedIntegralValueF (coord : GuardedCoordinate) (head : List GuardedAffineInterval)
    (P : ℚ) (tail : List GuardedTailInterval) : ClosedExpr :=
  collapseF ((⟨guardedAffineValue coord head, [], [], [], []⟩ : ClosedExpr).add
    (guardedTailValue P tail))

theorem eval_guardedIntegralValueF (coord : GuardedCoordinate)
    (head : List GuardedAffineInterval) (P : ℚ) (tail : List GuardedTailInterval) :
    (guardedIntegralValueF coord head P tail).eval =
      (guardedIntegralValue coord head P tail).eval := by
  unfold guardedIntegralValueF guardedIntegralValue
  rw [eval_collapseF, ClosedExpr.eval_collapseDigammaGrids, ClosedExpr.eval_norm]

section

variable (compileHead : GExpr → ℚ → ℚ → List GuardedAffineTerm)
  (tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm))

/-- `GExpr.integrate` with the fast post stage. -/
def integrateF (E : GExpr) (X : ℚ) : Option ClosedExpr :=
  match tailEmit E X with
  | none => none
  | some (U, P, T) =>
      some (guardedIntegralValueF .direct (guardedAffineEmit (1 / U) X (compileHead E X U)) P
        (guardedTailEmit U P T))

variable
  (compileHead_ae : ∀ (E : GExpr) {X : ℚ} (h : E.WFCore X) {U : ℚ} (hU : 0 < U)
    (hUX : 1 / X ≤ U),
    E.cont =ᵐ[volume.restrict (Ioo (U : ℝ)⁻¹ (X : ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1 / U) X (compileHead E X U)))
  (tailEmit_tailAE : ∀ (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : tailEmit E X = some (U, P, T)),
    ∃ t : E.TailAE X, t.start = U ∧ t.period = P ∧ t.terms = T)
  (tailEmit_integrable : ∀ (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : tailEmit E X = some (U, P, T)),
    IntegrableOn (guardedTailIntegrand U P (guardedTailEmit U P T)) (Ioi (U : ℝ)))

include compileHead_ae tailEmit_tailAE tailEmit_integrable in
theorem integrateF_eval (E : GExpr) {X : ℚ} (h : E.WFCore X) {e : ClosedExpr}
    (he : integrateF compileHead tailEmit E X = some e) :
    (∫ x in Ioo 0 (X : ℝ), E.cont x) = e.eval ∧ e.WF := by
  cases hTail : tailEmit E X with
  | none => simp [integrateF, hTail] at he
  | some out =>
    obtain ⟨U, P, T⟩ := out
    have hplain : GExpr.integrate compileHead tailEmit E X =
        some (guardedIntegralValue .direct (guardedAffineEmit (1 / U) X (compileHead E X U)) P
          (guardedTailEmit U P T)) := by
      simp [GExpr.integrate, hTail]
    obtain ⟨hv, _⟩ := GExpr.integrate_eval compileHead tailEmit compileHead_ae tailEmit_tailAE
      tailEmit_integrable E h hplain
    have he' : guardedIntegralValueF .direct (guardedAffineEmit (1 / U) X (compileHead E X U)) P
        (guardedTailEmit U P T) = e := by
      simpa only [integrateF, hTail, Option.some.injEq] using he
    subst he'
    refine ⟨hv.trans (eval_guardedIntegralValueF _ _ _ _).symm, ?_⟩
    obtain ⟨t, hU, hP, hT⟩ := tailEmit_tailAE E h hTail
    subst hU
    subst hP
    subst hT
    unfold guardedIntegralValueF
    apply collapseF_wf
    apply ClosedExpr.add_wf (by simp [ClosedExpr.WF])
    exact tailValue_wf t.start t.period _ t.start_pos t.period_pos
      (fun s hs => ⟨(guardedTailEmit_bounds _ _ _ hs).1, (guardedTailEmit_bounds _ _ _ hs).2.1⟩)

/-- `classIntegrate` with the fast post stage. -/
def classIntegrateF (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  let us := unitResidues M
  (us.mapM fun u => integrateF compileHead tailEmit (E u) X).map fun es =>
    collapseN (ClosedExpr.smul ((us.length : ℚ)⁻¹)
      (es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩))

include compileHead_ae tailEmit_tailAE tailEmit_integrable in
theorem classIntegrateF_eval (M : ℕ) [NeZero M] (E : ℕ → GExpr) {X : ℚ}
    (h : ∀ u < M, Nat.Coprime u M → (E u).WFCore X) {e : ClosedExpr}
    (he : classIntegrateF compileHead tailEmit M E X = some e) :
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 (X : ℝ), (E r.val).cont x) = e.eval ∧
      e.WF := by
  let read := fun u => integrateF compileHead tailEmit (E u) X
  let value := fun u => ∫ x in Ioo 0 (X : ℝ), (E u).cont x
  change ((unitResidues M).mapM read).map (fun es =>
    collapseN (ClosedExpr.smul ((unitResidues M).length : ℚ)⁻¹
      (es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩))) = some e at he
  cases hs : (unitResidues M).mapM read with
  | none => simp [hs] at he
  | some es =>
    let total := es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩
    have he' : collapseN (ClosedExpr.smul ((unitResidues M).length : ℚ)⁻¹ total) = e := by
      simpa only [hs, Option.map_some, Option.some.injEq] using he
    subst e
    obtain ⟨hv, hw⟩ := eval_add_of_mapM read value (unitResidues M) es hs (fun u hu e he => by
      obtain ⟨hLt, hUnit⟩ := (unitResidues_mem M u).mp hu
      exact integrateF_eval compileHead tailEmit compileHead_ae tailEmit_tailAE
        tailEmit_integrable (E u) (h u hLt hUnit) he)
    refine ⟨?_, collapseN_wf (closedSmul_wf _ hw)⟩
    rw [eval_collapseN, ClosedExpr.eval_smul, Rat.cast_inv,
      Rat.cast_natCast, unitResidues_length, hv, unitResidues_sum]

end

/-- The canonical class integrator with the fast post stage. -/
def classIntegrateFC (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  classIntegrateF GExpr.compileHead GExpr.tailEmit M E X

theorem classIntegrateFC_eval (M : ℕ) [NeZero M] (E : ℕ → GExpr) {X : ℚ}
    (h : ∀ u < M, Nat.Coprime u M → (E u).WFCore X) {e : ClosedExpr}
    (he : classIntegrateFC M E X = some e) :
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 (X : ℝ), (E r.val).cont x) = e.eval ∧
      e.WF :=
  classIntegrateF_eval GExpr.compileHead GExpr.tailEmit
    (fun E _ h _ hU hUX => GExpr.compileHead_ae E h hU hUX)
    (fun E _ h _ _ _ he => GExpr.tailEmit_tailAE E h he)
    (fun E _ h _ _ _ he => GExpr.tailEmit_integrable E h he) M E h he

/-- The content theorem on the fast post stage: `ConstructionType.root_contentC` with
`classIntegrateFC`. -/
theorem rootContentF {Design : Type} {Covers : Design → Prop}
    {L : ContentLaw Design Covers} (T : ConstructionType GExpr.tailEmit L) (d : Design)
    (hd : Covers d) {e : ClosedExpr}
    (he : classIntegrateFC (T.conductor d) (T.template (L.compile d)) (T.window d) = some e) :
    (((e.eval + ∑ p ∈ T.special d, ((T.specialRate d p : ℚ) : ℝ) * Real.log p : ℝ)) : EReal) ≤
      liminf (fun k : ℕ =>
        masterIntContent (L.valuation d (L.scale d k))
          (primeWindow ((T.window d : ℝ))⁻¹ (L.scale d k)) 0 (L.scale d k)) atTop :=
  ConstructionType.root_content classIntegrateFC profileContentCellData
    (fun M _ E _ h _ he => classIntegrateFC_eval M E h he) T d hd he

/-- The integer-evaluator class integrator (head and tail at denominator `D`) with the fast post
stage; the plug-in next to `classIntegrateI`. -/
def classIntegrateIN (D : ℕ) (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  classIntegrateF (compileHeadFastD D) (Tail.tailEmitFastD D) M E X

theorem classIntegrateIN_eq {D : ℕ} (hD : 0 < D) : classIntegrateIN D = classIntegrateFC := by
  funext M E X
  unfold classIntegrateIN classIntegrateFC
  rw [compileHeadFastD_eq hD, Tail.tailEmitFastD_eq hD]

#print axioms integrateF_eval
#print axioms classIntegrateF_eval
#print axioms rootContentF
#print axioms classIntegrateIN_eq

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm
