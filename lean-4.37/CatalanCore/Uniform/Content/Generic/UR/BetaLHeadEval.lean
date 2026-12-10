module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadBody
public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadA
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Eval
public import CatalanCore.Uniform.Content.Machine.IntEval.IntIntegrate

/-! # Beta lookup head, BH5: the evaluator and its equality with B0

`betaB0EvalL` is the shared class integrator on the padded B0 template with the lookup head
(`betaHeadL`) and the integer tail.  `betaB0EvalL_eq : betaB0EvalL I D = betaB0Eval`: the head
enters the integrator only through its rational value, which `betaHeadL_value` proves equal, so
the output `ClosedExpr` is syntactically the B0 evaluator's.  `betaFastEvalVL` is the type's
value-equal fast evaluator with that `run`, so `root_content_fastC` applies to it unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.UR.IntEval
open CatalanCore.Uniform.Content.Generic.HOL

theorem mapM_congr_opt {α β : Type} (f g : α → Option β) :
    ∀ (L : List α), (∀ a ∈ L, f a = g a) → L.mapM f = L.mapM g
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.mapM_cons, h a List.mem_cons_self,
      mapM_congr_opt f g as (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem classIntegrate_congr (H1 H2 : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T1 T2 : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (M : ℕ) (E : ℕ → GExpr) (X : ℚ)
    (h : ∀ u ∈ unitResidues M,
      GExpr.integrate H1 T1 (E u) X = GExpr.integrate H2 T2 (E u) X) :
    classIntegrate H1 T1 M E X = classIntegrate H2 T2 M E X := by
  have e := mapM_congr_opt (fun u => GExpr.integrate H1 T1 (E u) X)
    (fun u => GExpr.integrate H2 T2 (E u) X) (unitResidues M) h
  simp only [classIntegrate]
  rw [e]

theorem integrate_congr_head (H1 H2 : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (E : GExpr) (X : ℚ)
    (h : ∀ U : ℚ, guardedAffineValue .direct (guardedAffineEmit (1 / U) X (H1 E X U)) =
      guardedAffineValue .direct (guardedAffineEmit (1 / U) X (H2 E X U))) :
    GExpr.integrate H1 T E X = GExpr.integrate H2 T E X := by
  unfold GExpr.integrate
  cases T E X with
  | none => rfl
  | some out =>
    obtain ⟨U, P, T'⟩ := out
    simp only [guardedIntegralValue, h U]

/-- The lookup evaluator: the class integrator with the lookup head and the integer tail. -/
def betaB0EvalL (I : BetaAIface) (D : BetaScheme → ℕ) (S : BetaScheme) : Option ClosedExpr :=
  classIntegrate (fun _ => betaHeadL I S (D S)) (Tail.tailEmitFastD (D S)) 1
    (fun _ => betaTemplateB0PadOf S) (betaWindow S)

/-- **The lookup evaluator equals the B0 evaluator.** -/
theorem betaB0EvalL_eq (I : BetaAIface) (D : BetaScheme → ℕ) (hD : ∀ S, 0 < D S) :
    betaB0EvalL I D = betaB0Eval := by
  funext S
  unfold betaB0EvalL betaB0Eval classIntegrateC
  rw [Tail.tailEmitFastD_eq (hD S)]
  apply classIntegrate_congr
  intro u _
  apply integrate_congr_head
  intro U
  exact betaHeadL_value I S (hD S) (betaWindow S) U

/-- The type's value-equal fast evaluator with the lookup head. -/
def betaFastEvalVL (I : BetaAIface) (D : BetaScheme → ℕ) (hD : ∀ S, 0 < D S) : betaType.FastEvalV where
  run := betaB0EvalL I D
  run_eval := by
    intro S hS e' he'
    rw [betaB0EvalL_eq I D hD] at he'
    exact betaFastEvalV.run_eval S hS e' he'

theorem betaFastEvalVL_run (I : BetaAIface) (D : BetaScheme → ℕ) (hD : ∀ S, 0 < D S) :
    (betaFastEvalVL I D hD).run = betaB0Eval := betaB0EvalL_eq I D hD

/-- The Beta lookup evaluator with part A built, at the denominator pick `D`. -/
def betaFastEvalVLA (D : BetaScheme → ℕ) (hD : ∀ S, 0 < D S) : betaType.FastEvalV :=
  betaFastEvalVL betaAIface D hD

theorem betaFastEvalVLA_run (D : BetaScheme → ℕ) (hD : ∀ S, 0 < D S) :
    (betaFastEvalVLA D hD).run = betaB0Eval := betaB0EvalL_eq betaAIface D hD

#print axioms betaB0EvalL_eq
#print axioms betaFastEvalVLA

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
