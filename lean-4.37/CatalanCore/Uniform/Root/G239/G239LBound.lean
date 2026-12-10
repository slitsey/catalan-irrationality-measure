module

public import CatalanCore.Uniform.Root.G239.G239LE
public import CatalanCore.Uniform.Content.Generic.Eval.FastPsiRow53
public import CatalanCore.Uniform.Content.Generic.Eval.KernelKit
public import CatalanCore.Uniform.Content.Generic.UR.BetaTypeMeasure

/-! # G239 hv: the fast psi lower bound and the root value bound -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CatalanCore.Uniform.Root.G239

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.BetaLHead CatalanCore.Uniform.Content.Generic
  CatalanCore.Uniform.Content.Generic.UR.IntEval
  CatalanCore.Uniform.Content.Generic.Eval

def g239PsiC0 : List (ℚ × ℚ) := g239E.psi.take 297
def g239PsiC1 : List (ℚ × ℚ) := (g239E.psi.drop 297).take 297
def g239PsiC2 : List (ℚ × ℚ) := (g239E.psi.drop 594).take 297
def g239PsiC3 : List (ℚ × ℚ) := g239E.psi.drop 891

theorem g239_psi_split : g239E.psi = g239PsiC0 ++ (g239PsiC1 ++ (g239PsiC2 ++ g239PsiC3)) := by
  decide +kernel

theorem g239_psiOK : psiWeightZero g239E.psi = true := by decide +kernel
theorem g239_unit0 : psiAtomsInUnit g239PsiC0 = true := by decide +kernel
theorem g239_unit1 : psiAtomsInUnit g239PsiC1 = true := by decide +kernel
theorem g239_unit2 : psiAtomsInUnit g239PsiC2 = true := by decide +kernel
theorem g239_unit3 : psiAtomsInUnit g239PsiC3 = true := by decide +kernel
theorem g239_psi1 : g239E.psi1 = [] := by decide +kernel
theorem g239_lg : g239E.logGamma = [] := rfl

theorem g239_chunk0 : decide (-4603421048512983210 ≤ (jetPsiTicks (closedOddScale 53) 53 24 (fastRows fastPsiRow53) g239PsiC0).lo) = true := by
  decide +kernel
theorem g239_chunk1 : decide (-616764817264662172 ≤ (jetPsiTicks (closedOddScale 53) 53 24 (fastRows fastPsiRow53) g239PsiC1).lo) = true := by
  decide +kernel
theorem g239_chunk2 : decide (329416757151443805 ≤ (jetPsiTicks (closedOddScale 53) 53 24 (fastRows fastPsiRow53) g239PsiC2).lo) = true := by
  decide +kernel
theorem g239_chunk3 : decide (229139952204077143 ≤ (jetPsiTicks (closedOddScale 53) 53 24 (fastRows fastPsiRow53) g239PsiC3).lo) = true := by
  decide +kernel

theorem g239_rest : encloseContains (fastPsiRest g239E) 34 (-59486867691798291) (-59486867691798290) (10 ^ 13) = true := by
  decide +kernel

theorem g239_rest_wf : (fastPsiRest g239E).WF :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem g239E_lower : (-62074591702660185 / 10 ^ 13 : ℝ) ≤ g239E.eval := by
  have hT : 0 < closedOddScale 53 := closedOddScale_pos 53
  have hc : ∀ (atoms : List (ℚ × ℚ)) (L : ℤ), psiAtomsInUnit atoms = true →
      decide (L ≤ (jetPsiTicks (closedOddScale 53) 53 24 (fastRows fastPsiRow53) atoms).lo) = true →
      (L : ℝ) / (closedOddScale 53 : ℕ) ≤
        ClosedExpr.evalTerms (fun q : ℚ => psiR (q : ℝ) - psiR (7 / 2)) atoms :=
    fun atoms L ha h => fastPsi_chunk_lower _ 53 24 hT fastPsiRow53 fastPsiRow53_ok atoms ha L h
  have h0 := hc _ _ g239_unit0 g239_chunk0
  have h1 := hc _ _ g239_unit1 g239_chunk1
  have h2 := hc _ _ g239_unit2 g239_chunk2
  have h3 := hc _ _ g239_unit3 g239_chunk3
  have h23 := fastPsi_lower_append _ _ _ _ _ _ h2 h3
  have h123 := fastPsi_lower_append _ _ _ _ _ _ h1 h23
  have h0123 := fastPsi_lower_append _ _ _ _ _ _ h0 h123
  rw [← g239_psi_split] at h0123
  have hB := (encloseContains_sound _ g239_rest_wf 34 _ _ _ g239_rest).1
  have := fastPsi_eval_lower g239E g239_psi1 g239_lg g239_psiOK (closedOddScale 53) _ _ hB h0123
  refine le_trans ?_ this
  norm_num [closedOddScale]

theorem g239_hv (e : ClosedExpr) (h : e.eval = g239E.eval) :
    (-6461151039 / 1000000 : ℝ) ≤ (betaType.rootValue betaG239 e).eval := by
  rw [ConstructionType.rootValue_eval]
  have hs : ∑ p ∈ betaType.special betaG239, ((betaType.specialRate betaG239 p : ℚ) : ℝ) * Real.log p
      = -366 * Real.log 2 := by
    have h1 : betaType.special betaG239 = {2} := rfl
    have h2 : betaType.specialRate betaG239 2 = -366 := by
      show -betaRawWildCost betaG239 = -366
      norm_num [betaRawWildCost, HOL.BetaScheme.Hdeg, HOL.BetaScheme.C, HOL.BetaScheme.L, betaG239]
    rw [h1, Finset.sum_singleton, h2]
    norm_num
  rw [hs, h]
  have hl := Real.log_two_lt_d9
  have hE := g239E_lower
  norm_num at hl hE ⊢
  linarith

#print axioms g239_hv

end CatalanCore.Uniform.Root.G239
