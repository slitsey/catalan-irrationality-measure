module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailEval
public import CatalanCore.Uniform.Content.Machine.IntEval.MemoCall
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailLayer

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt memo2 tbl2Ok memo2_eq)
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
  (IP ISpan IPc ISer Sc chooseSeriesLayer sumSeriesLayer serQ)


/-- The tail callback type of the layered series evaluators. -/
abbrev TailCb := List IP → ISpan → Option (ISer Sc)

/-- The `j` binders above a middle series evaluator that sits under the innermost `m` binders. -/
def bindLookupUp (S : BetaScheme) (D P : ℕ) (m : ℕ) (mid : TailCb) : ℕ → TailCb
  | 0 => mid
  | j + 1 => fun env w =>
    sumSeriesLayer D P env w (.floor (betaForm S (Fin.ofNat 7 (6 - (m + j)))).toAffine)
      (.floor (betaForm S (Fin.ofNat 7 (6 - (m + j)))).toAffine) (bindLookupUp S D P m mid j)

theorem bindLookupT_add (I : BetaAIface) (S : BetaScheme) (D P m j : ℕ) :
    bindLookupT I S D P (m + j) = bindLookupUp S D P m (bindLookupT I S D P m) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (fun env w => sumSeriesLayer D P env w (.floor (betaForm S (Fin.ofNat 7 (6 - (m + j)))).toAffine)
      (.floor (betaForm S (Fin.ofNat 7 (6 - (m + j)))).toAffine) (bindLookupT I S D P (m + j))) = _
    simp only [bindLookupUp]
    rw [ih]

/-- `tailSeriesL` with the calls at the cut (`m` binders left) answered from a table. -/
def tailSeriesLMemo (I : BetaAIface) (S : BetaScheme) (D P m j : ℕ)
    (tbl : List ((List IP × ISpan) × Option (ISer Sc))) (w : ISpan) : Option (ISer Sc) :=
  chooseSeriesLayer D P [] w (betaPadGuard (betaPadN S))
    (bindLookupUp S D P m (memo2 tbl (bindLookupT I S D P m)) j [])
    (bindLookupUp S D P m (memo2 tbl (bindLookupT I S D P m)) j [])

theorem tailSeriesLMemo_eq (I : BetaAIface) (S : BetaScheme) (D P m j : ℕ)
    (tbl : List ((List IP × ISpan) × Option (ISer Sc))) (hmj : m + j = 7)
    (h : tbl2Ok (bindLookupT I S D P m) tbl = true) :
    tailSeriesLMemo I S D P m j tbl = tailSeriesL I S D P := by
  funext w
  have e : bindLookupUp S D P m (memo2 tbl (bindLookupT I S D P m)) j = bindLookupT I S D P 7 := by
    rw [memo2_eq tbl _ h, ← bindLookupT_add, hmj]
  unfold tailSeriesLMemo tailSeriesL
  rw [e]


/-- The emission half of `betaTailL`, from the series. -/
def tailEmitOfSeries (D : ℕ) (Pq U : ℚ) (xs : ISer Sc) : Option (ℚ × ℚ × List RootTailTerm) :=
  let ys := serQ D xs
  if TailCompiler.checkCover (U + Pq) U ys then
    (TailCompiler.traverse (TailCompiler.checkLeaf Pq) ys).map fun terms => (U, Pq, terms)
  else none

/-- `betaTailL` from a series check and an emission check. -/
theorem betaTailL_of_series (I : BetaAIface) (S : BetaScheme) (D P : ℕ) (X : ℚ) (xs : ISer Sc)
    (hs : tailSeriesL I S D (Max.max 1 P)
      ⟨Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X)),
        Pt.ofRat (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X) + ((Max.max 1 P : ℕ) : ℚ))⟩ = some xs) :
    betaTailL I S D P X = tailEmitOfSeries D ((Max.max 1 P : ℕ) : ℚ)
      (Max.max (((Max.max 1 P : ℕ) : ℚ)) (1 / X)) xs := by
  unfold betaTailL
  dsimp only
  rw [hs]
  rfl

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
