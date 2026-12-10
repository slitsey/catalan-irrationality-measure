module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTail
public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailBody

/-! # Beta lookup tail, BT2: the evaluator with both fast halves

`betaB0EvalLT` is the class integrator with the lookup head and the lookup tail.  The head half is
proved equal (`betaHeadL_value`).  The tail half is NOT proved: `hT` below, the equality of
`betaTailL` with `GExpr.tailEmit` on the padded B0 template, is an explicit hypothesis of
`betaB0EvalLT_eq`.  (The lookup series splits a window at the crossings of all 26 guard series, so it
refines the plain series; the equality needs the refinement lemma and a cancellation lemma for the
seam terms of `guardedTailValue`.)  `betaB0EvalL_eq` (fast head, integer tail) is unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL

theorem integrate_congr_tail (H : GExpr → ℚ → ℚ → List GuardedAffineTerm)
    (T1 T2 : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm)) (E : GExpr) (X : ℚ)
    (h : T1 E X = T2 E X) : GExpr.integrate H T1 E X = GExpr.integrate H T2 E X := by
  unfold GExpr.integrate
  rw [h]

/-- The evaluator with the lookup head and the lookup tail (`P S` is the tail period pick). -/
def betaB0EvalLT (I : BetaAIface) (D P : BetaScheme → ℕ) (S : BetaScheme) : Option ClosedExpr :=
  classIntegrate (fun _ => betaHeadL I S (D S)) (fun _ X => betaTailL I S (D S) (P S) X) 1
    (fun _ => betaTemplateB0PadOf S) (betaWindow S)

/-- Both halves fast, equal to B0 given the tail equality `hT`. -/
theorem betaB0EvalLT_eq (I : BetaAIface) (D P : BetaScheme → ℕ) (hD : ∀ S, 0 < D S)
    (hT : ∀ (S : BetaScheme) (X : ℚ),
      betaTailL I S (D S) (P S) X = (betaTemplateB0PadOf S).tailEmit X) :
    betaB0EvalLT I D P = betaB0Eval := by
  funext S
  unfold betaB0EvalLT betaB0Eval classIntegrateC
  apply classIntegrate_congr
  intro u _
  rw [integrate_congr_tail _ _ GExpr.tailEmit _ _ (hT S _)]
  apply integrate_congr_head
  intro U
  exact betaHeadL_value I S (hD S) (betaWindow S) U

open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail (serQ_eq)

/-- **hT.** The lookup tail is the expression-driven tail, for every design, at any positive `D` and a
period `P` that agrees with the template's period (`max 1 P = max 1 (scorePeriod E)`). -/
theorem betaTailL_eq {D : ℕ} (hD : 0 < D) (P : ℕ) (S : BetaScheme)
    (hP : Max.max 1 P = Max.max 1 (TailCompiler.scorePeriod (betaTemplateB0PadOf S))) (X : ℚ) :
    betaTailL betaAIface S D P X = (betaTemplateB0PadOf S).tailEmit X := by
  unfold betaTailL
  dsimp only
  cases hts : tailSeriesL betaAIface S D (Max.max 1 P)
      ⟨Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X)),
        Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X) + ((Max.max 1 P : ℕ) : ℚ))⟩ with
  | none => rfl
  | some xs =>
    have hw : (⟨Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X)),
        Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X) + ((Max.max 1 P : ℕ) : ℚ))⟩ :
          IntEval.Tail.ISpan).Ok := ⟨Pt.ofRat_ok _, Pt.ofRat_ok _⟩
    have hpos : (0 : ℚ) < ((Max.max 1 P : ℕ) : ℚ) := by
      have : 0 < Max.max 1 P := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
      exact_mod_cast this
    have hne : (⟨Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X)),
        Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X) + ((Max.max 1 P : ℕ) : ℚ))⟩ :
          IntEval.Tail.ISpan).NE := by
      simp only [IntEval.Tail.ISpan.NE, IntEval.Tail.ISpan.toSpan, Pt.ofRat_toRat]
      linarith
    obtain ⟨_, e⟩ := tailSeriesL_rel hD (Max.max 1 P) S _ hw hne xs hts
    simp only [IntEval.Tail.ISpan.toSpan, Pt.ofRat_toRat, List.map_nil] at e
    unfold GExpr.tailEmit
    dsimp only
    rw [← hP, e, serQ_eq]
    simp only [bind, Option.bind]
    split
    · cases TailCompiler.traverse (TailCompiler.checkLeaf _) (IntEval.Tail.ser (IntEval.Tail.Sc.toScore D) xs) <;> rfl
    · rfl

/-- Both halves fast, equal to B0, with no tail hypothesis. -/
theorem betaB0EvalLT_uncond (D P : BetaScheme → ℕ) (hD : ∀ S, 0 < D S)
    (hP : ∀ S, Max.max 1 (P S) = Max.max 1 (TailCompiler.scorePeriod (betaTemplateB0PadOf S))) :
    betaB0EvalLT betaAIface D P = betaB0Eval :=
  betaB0EvalLT_eq betaAIface D P hD (fun S X => betaTailL_eq (hD S) (P S) S (hP S) X)

def betaFastEvalVLT (D P : BetaScheme → ℕ) (hD : ∀ S, 0 < D S)
    (hP : ∀ S, Max.max 1 (P S) = Max.max 1 (TailCompiler.scorePeriod (betaTemplateB0PadOf S))) :
    betaType.FastEvalV where
  run := betaB0EvalLT betaAIface D P
  run_eval := by
    intro S hS e' he'
    rw [betaB0EvalLT_uncond D P hD hP] at he'
    exact betaFastEvalV.run_eval S hS e' he'

#print axioms betaB0EvalLT_eq
#print axioms betaTailL_eq
#print axioms betaB0EvalLT_uncond
#print axioms betaFastEvalVLT

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
