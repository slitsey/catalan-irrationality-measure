module

public import CatalanCore.Uniform.Root.G239.G239LHead
public import CatalanCore.Uniform.Root.G239.G239LRaw
public import CatalanCore.Uniform.Root.G239.G239LE
public import CatalanCore.Uniform.Content.Machine.IntEval.NormCollapse

/-! # G239 post stage (INTEVAL-NORM staged recipe on literals) -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CatalanCore.Uniform.Root.G239

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.BetaLHead
  CatalanCore.Uniform.Content.Generic.UR.IntEval
  CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

def g239E0 : ClosedExpr := (⟨g239HeadRat, [], [], [], []⟩ : ClosedExpr).add g239Raw

theorem g239_allPos : allPosB g239E0 = true := by decide +kernel

theorem g239_n_rat : (normPsiF g239E0.psi).1 = g239N1Rat - g239E0.rat := by decide +kernel

theorem g239_n_psi : (normPsiF g239E0.psi).2 = g239N1.psi := by
  decide +kernel

theorem g239_n_rest : mergeN g239E0.logs = [] ∧ mergeQ g239E0.psi1 = [] ∧ mergeQ g239E0.logGamma = [] := by
  decide +kernel

theorem g239_normF : normF g239E0 = g239N1 := by
  have h1 : normPsiF g239E0.psi = (g239N1Rat - g239E0.rat, g239N1.psi) :=
    Prod.ext g239_n_rat g239_n_psi
  rw [normF_eq_of g239_allPos h1 g239_n_rest.1 g239_n_rest.2.1 g239_n_rest.2.2]
  have : g239E0.rat + (g239N1Rat - g239E0.rat) = g239N1Rat := by ring
  simp only [this]
  rfl

theorem g239_c1 : cleanF g239N1 = g239N1 := by decide +kernel
theorem g239_c2 : collapseStep g239N1 = g239C1 := by decide +kernel
theorem g239_c3 : cleanF g239C1 = g239E := by decide +kernel

theorem g239_collapseF : collapseF g239E0 = g239E := by
  unfold collapseF
  rw [g239_normF]
  exact collapseN_eq_of g239_c1 g239_c2 g239_c3

theorem g239_c4 : cleanF g239E = g239E := by decide +kernel
theorem g239_c5 : collapseStep g239E = g239E := by decide +kernel
theorem g239_smul : ClosedExpr.smul 1 (g239E.add ⟨0, [], [], [], []⟩) = g239E := by decide +kernel

theorem g239_collapseN : collapseN (ClosedExpr.smul 1 (g239E.add ⟨0, [], [], [], []⟩)) = g239E := by
  rw [g239_smul]
  exact collapseN_eq_of g239_c4 g239_c5 g239_c4

#print axioms g239_collapseF
#print axioms g239_collapseN

end CatalanCore.Uniform.Root.G239
