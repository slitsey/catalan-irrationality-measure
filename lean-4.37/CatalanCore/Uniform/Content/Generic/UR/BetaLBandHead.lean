module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadEval
public import CatalanCore.Uniform.Content.Machine.IntEval.MemoCall

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.UR.IntEval
open CatalanCore.Uniform.Content.Generic.HOL

/-- The head callback type of the layered evaluators. -/
abbrev HeadCb := List ℤ → Pt → Pt → Option (List (R F))

/-- The innermost `n` floor binders around `inner` (the first of them has index `7 - n`). -/
def bindNI (S : BetaScheme) (inner : HeadCb) : ℕ → HeadCb
  | 0 => inner
  | n + 1 => binderI S (Fin.ofNat 7 (6 - n)) (bindNI S inner n)

/-- The `j` binders above a middle evaluator that sits under the innermost `m` binders. -/
def bindUpI (S : BetaScheme) (m : ℕ) (mid : HeadCb) : ℕ → HeadCb
  | 0 => mid
  | j + 1 => binderI S (Fin.ofNat 7 (6 - (m + j))) (bindUpI S m mid j)

theorem bindNI_add (S : BetaScheme) (inner : HeadCb) (m : ℕ) (j : ℕ) :
    bindNI S inner (m + j) = bindUpI S m (bindNI S inner m) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show binderI S (Fin.ofNat 7 (6 - (m + j))) (bindNI S inner (m + j)) = _
    simp only [bindUpI]
    rw [ih]

theorem bindI_eq_bindNI (S : BetaScheme) (inner : HeadCb) : bindI S inner = bindNI S inner 7 := rfl

/-- `headI` with the calls at the cut (`m` binders left) answered from a table. -/
def headIMemo (I : BetaAIface) (S : BetaScheme) (D m j : ℕ)
    (tbl : List ((List ℤ × Pt × Pt) × Option (List (R F)))) (lo hi : Pt) : Option (List (R F)) :=
  padI (betaPadN S) (bindUpI S m (memo3 tbl (bindNI S (bodyI I S D) m)) j) [] lo hi

/-- A table that agrees with the evaluator at its keys changes nothing. -/
theorem headIMemo_eq (I : BetaAIface) (S : BetaScheme) (D m j : ℕ)
    (tbl : List ((List ℤ × Pt × Pt) × Option (List (R F)))) (hmj : m + j = 7)
    (h : tbl3Ok (bindNI S (bodyI I S D) m) tbl = true) :
    headIMemo I S D m j tbl = headI I S D := by
  funext lo hi
  have e : bindUpI S m (memo3 tbl (bindNI S (bodyI I S D) m)) j = bindI S (bodyI I S D) := by
    rw [memo3_eq tbl _ h, ← bindNI_add, hmj]
    rfl
  unfold headIMemo headI
  rw [e]

/-- The value of a head run list as the integrator reads it. -/
def headVal (D : ℕ) (X U : ℚ) (rs : List (R F)) : ℚ :=
  guardedAffineValue .direct (guardedAffineEmit (1 / U) X
    ((rs.map (R.toRunF D)).map GExpr.HeadCompile.term))

/-- **Head by call table.** The value the integrator reads from `betaHeadL`, from the table. -/
theorem betaHeadL_val_of_memo (I : BetaAIface) (S : BetaScheme) (D m j : ℕ)
    (tbl : List ((List ℤ × Pt × Pt) × Option (List (R F)))) (hmj : m + j = 7)
    (h : tbl3Ok (bindNI S (bodyI I S D) m) tbl = true) {X U r : ℚ} (hc : 0 < U ∧ 1 / U < X)
    (hr : (headIMemo I S D m j tbl (Pt.ofRat (1 / U)) (Pt.ofRat X)).map (headVal D X U) = some r) :
    guardedAffineValue .direct (guardedAffineEmit (1 / U) X (betaHeadL I S D X U)) = r := by
  rw [headIMemo_eq I S D m j tbl hmj h] at hr
  unfold betaHeadL
  rw [if_pos hc]
  cases hh : headI I S D (Pt.ofRat (1 / U)) (Pt.ofRat X) with
  | none => rw [hh] at hr; cases hr
  | some rs =>
    rw [hh] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    exact hr

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
