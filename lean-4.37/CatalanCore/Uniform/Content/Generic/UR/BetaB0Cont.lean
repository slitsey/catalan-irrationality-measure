module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Template
public import CatalanCore.Uniform.Content.Generic.UR.BetaType
public import CatalanCore.Uniform.Content.Machine.FastEvalV

/-! # Beta B0: from leaf agreement to `FastEvalV` (BB-cont, assembly)

`BetaB0Core` is the pointwise statement the paper's B0 theorem proves: at every real `x > 0`, at
every type `(d, π, σ)` whose three guards hold at the floors read from the seven forms, the full
gain expression and the B0 gain expression have the same continuous value.  `betaFastEvalV_of_core`
turns it into the type's `FastEvalV`: the two templates have the same `betaSelect` skeleton, hence
the same `cont` at every `x > 0`; the integrator's `classIntegrateC_eval` (applied to both) gives the
equality of values; the plain integrator succeeds by `betaTemplatePad_tail_ok`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric
  MeasureTheory Set

noncomputable section

/-- The `k`th form at the real `x`: `icpt + slope / x`. -/
def betaFormAt (S : BetaScheme) (k : Fin 7) (x : ℝ) : ℝ :=
  ((betaIcpt k : ℚ) : ℝ) + ((betaSlope S k : ℚ) : ℝ) * x⁻¹

/-- The environment of the seven floors at `x` (innermost binder first). -/
def betaEnvAt (S : BetaScheme) (x : ℝ) : List ℤ :=
  [⌊betaFormAt S 6 x⌋, ⌊betaFormAt S 5 x⌋, ⌊betaFormAt S 4 x⌋, ⌊betaFormAt S 3 x⌋,
    ⌊betaFormAt S 2 x⌋, ⌊betaFormAt S 1 x⌋, ⌊betaFormAt S 0 x⌋]

theorem betaForm_cont (S : BetaScheme) (k : Fin 7) (env : List ℤ) (x : ℝ) :
    (betaForm S k).toAffine.cont env x = betaFormAt S k x := by
  simp [betaForm, ReciprocalAffine.toAffine, Affine.cont, betaFormAt, betaC, Coeff.eval,
    ICoeff.eval]

theorem betaBind1_contAt (S : BetaScheme) (k : Fin 7) (E : GExpr) (env : List ℤ) (x : ℝ) :
    (GExpr.sum (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) E).contAt env x =
      E.contAt (⌊betaFormAt S k x⌋ :: env) x := by
  simp only [GExpr.contAt, IExpr.cont, betaForm_cont, GExpr.indices_self, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem betaBind_contAt (S : BetaScheme) (E : GExpr) (x : ℝ) :
    (betaBind S E).cont x = E.contAt (betaEnvAt S x) x := by
  unfold betaBind GExpr.cont
  simp only [betaBind1_contAt]
  rfl

theorem betaPad_contAt (N : ℕ) (E : GExpr) (env : List ℤ) (x : ℝ) :
    (betaPad N E).contAt env x = E.contAt env x := by
  simp [betaPad, GExpr.contAt]

theorem betaSelect_contAt_congr {α : Type} (g : α → Guard) (f1 f2 : α → GExpr) (env : List ℤ)
    (x : ℝ) (L : List α)
    (h : ∀ y ∈ L, (g y).cont env x → (f1 y).contAt env x = (f2 y).contAt env x) :
    (betaSelect g f1 L).contAt env x = (betaSelect g f2 L).contAt env x := by
  induction L with
  | nil => rfl
  | cons y l ih =>
    by_cases hg : (g y).cont env x
    · simp only [betaSelect, GExpr.contAt, if_pos hg]
      exact h y List.mem_cons_self hg
    · simp only [betaSelect, GExpr.contAt, if_neg hg]
      exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- **The core statement of B0** (leaf agreement), the pointwise form of the paper theorem. -/
def BetaB0Core : Prop :=
  ∀ S : BetaScheme, betaGuard S → ∀ x : ℝ, 0 < x → ∀ d ∈ betaDims, ∀ π ∈ betaCutOrders,
    ∀ σ ∈ betaPlusOrders,
    (betaDimGuard S d).cont (betaEnvAt S x) x → (betaCutGuard S π).cont (betaEnvAt S x) x →
    (betaPlusGuard S σ).cont (betaEnvAt S x) x →
    (betaGainExpr S d π σ).contAt (betaEnvAt S x) x =
      (betaGainExprB0 S d π σ).contAt (betaEnvAt S x) x

theorem betaTemplate_cont_eq (hc : BetaB0Core) (S : BetaScheme) (hS : betaGuard S) {x : ℝ}
    (hx : 0 < x) : (betaTemplateOf S).cont x = (betaTemplateB0Of S).cont x := by
  unfold betaTemplateOf betaTemplateB0Of
  rw [betaBind_contAt, betaBind_contAt]
  have htree : (betaTypeTree S fun d π σ => betaGainExpr S d π σ).contAt (betaEnvAt S x) x =
      (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ).contAt (betaEnvAt S x) x := by
    unfold betaTypeTree
    refine betaSelect_contAt_congr _ _ _ _ _ _ fun d hdm hd => ?_
    refine betaSelect_contAt_congr _ _ _ _ _ _ fun π hπm hπ => ?_
    exact betaSelect_contAt_congr _ _ _ _ _ _ fun σ hσm hσ =>
      hc S hS x hx d hdm π hπm σ hσm hd hπ hσ
  simp only [GExpr.contAt, htree]

theorem betaTemplatePadOf_cont_eq (hc : BetaB0Core) (S : BetaScheme) (hS : betaGuard S) {x : ℝ}
    (hx : 0 < x) : (betaTemplatePadOf S).cont x = (betaTemplateB0PadOf S).cont x := by
  unfold betaTemplatePadOf betaTemplateB0PadOf GExpr.cont
  rw [betaPad_contAt, betaPad_contAt]
  exact betaTemplate_cont_eq hc S hS hx

/-- The B0 evaluator: the shared class integrator on the padded B0 template. -/
def betaB0Eval (S : BetaScheme) : Option ClosedExpr :=
  classIntegrateC 1 (fun _ => betaTemplateB0PadOf S) (betaWindow S)

/-- **B0 as a value-equal fast evaluator, from the core statement.** -/
def betaFastEvalV_of_core (hc : BetaB0Core) : betaType.FastEvalV where
  run := betaB0Eval
  run_eval := by
    intro S hS e' he'
    have hE : (betaType.template (betaLawG.compile S)) = fun u => betaTemplatePad S.compile u := rfl
    have hsucc := classIntegrateC_success 1 (betaType.template (betaLawG.compile S))
      (betaWindow S) (fun u _ _ => betaTemplatePad_tail_ok S hS u)
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hsucc
    have h1 := (classIntegrateC_eval 1 (betaType.template (betaLawG.compile S))
      (fun u _ _ => betaTemplatePad_wf S hS u) he).1
    obtain ⟨h2, hw2⟩ := classIntegrateC_eval 1 (fun _ => betaTemplateB0PadOf S)
      (fun u _ _ => betaTemplateB0PadOf_wfCore S hS) he'
    refine ⟨e, he, ?_, hw2⟩
    rw [← h1, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx0 : 0 < x := hx.1
    show (betaTemplatePad S.compile r.val).cont x = (betaTemplateB0PadOf S).cont x
    rw [betaTemplatePad_compile]
    exact betaTemplatePadOf_cont_eq hc S hS hx0

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaFastEvalV_of_core
