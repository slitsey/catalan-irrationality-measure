module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadEval
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailLayer

/-! # Beta lookup tail, BT1: the tail series by tables, and the tail emitter

The integer tail (`Tail.intScoreSeries`) compiled the Beta body leaf by leaf from its expression.
Here the tree branch of the body is read from tables, as the head's is: on a window `w`

* 26 guard series (7 dimension guards, 12 cut comparisons, 6 plus comparisons, the true guard),
* the 7 residue series (the basis; already piecewise, `Tail.residueSeries`),

are computed once and combined by `Tail.overlay` into one refinement; on each piece the flags are
read, the type `(d, π, σ)` is selected as in the head (`firstIdx`/`chainFlag`), the atoms are the
weight-dot products of the basis scores (weights from part A's `betaWeightAt`), and the leaf is the
`chooseExtreme` envelope of the atoms.  Everything outside the tree branch (pad, the seven floor
binders, the above/window chooses, the pole) is `Tail.intScoreSeries`'s own code (`chooseSeriesLayer`,
`sumSeriesLayer` are its `.choose`/`.sum` cases with the body abstracted).

`betaTailL` is `Tail.tailEmitFastD` with this series, and with the tail period `P` supplied by the
caller (as `D` is), so that no walk over the template is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
  (IP ISpan IPc ISer Sc guardSeries residueSeries integerSeries sumSeries intScoreSeries chooseExtreme
    mapPieces refinePieces onePiece serQ chooseSeriesLayer sumSeriesLayer combineSer)

/-- Scores scaled by an integer. -/
def scSmul (z : ℤ) (x : Sc) : Sc :=
  ⟨⟨z * x.a.c, z * x.a.l, z * x.a.q⟩, ⟨z * x.b.c, z * x.b.l, z * x.b.q⟩⟩

/-- The weight-dot product of a basis of scores. -/
def dotS : List ℤ → List Sc → Sc
  | z :: zs, s :: ss => (scSmul z s).add (dotS zs ss)
  | _, _ => Sc.zero

/-- The envelope of the atoms: the `.max` fold of `betaGainExprB0`, innermost the zero score. -/
def envelopeT (P : ℕ) (w : ISpan) (atoms : List Sc) : Option (ISer Sc) :=
  atoms.foldr (fun a acc => do
    let ys ← acc
    refinePieces (fun w2 (p : Sc × Sc) => chooseExtreme P w2 true p.1 p.2)
      (IntEval.Tail.overlay (onePiece w a) ys)) (some (onePiece w Sc.zero))

/-- A series that is a single piece spanning the window (rationally): its value. -/
def singleOn {α : Type} (w : ISpan) : Option (ISer α) → Option α
  | some [p] => if p.span.lo.eq w.lo && p.span.hi.eq w.hi then some p.val else none
  | _ => none

/-- The type `(i, j, k)` selected by the table flags (12 cut comparisons, then 6 plus comparisons). -/
def typeOf (i : ℕ) (fl : List Bool) : Option (ℕ × ℕ × ℕ) :=
  let cf := fl.take 12
  let pf := (fl.drop 12).take 6
  match firstIdx (chainFlag (fun x y => cf.getD (pairIdx4 x y) false) true) betaCutOrders,
      firstIdx (chainFlag (fun x y => pf.getD (pairIdx3 x y) false) true) betaPlusOrders with
  | some j, some k => some (i, j, k)
  | _, _ => none

/-- Adjacent cells have distinct types (the seams of the table are exactly the type changes). -/
def adjDistinct (i : ℕ) : ISer (List Bool) → Bool
  | a :: b :: rest => (typeOf i a.val != typeOf i b.val) && adjDistinct i (b :: rest)
  | _ => true

/-- The tree branch (`aff` excluded) on a window: the 7 dimension guards and the 7 residues are single
pieces (checked; their values are read), the 18 cut and plus comparison series are overlaid once into
cells, adjacent cells must have distinct types (checked), and each cell is a leaf by the weights. -/
def treeLookupT (I : BetaAIface) (S : BetaScheme) (D P : ℕ) (env : List IP) (w : ISpan) :
    Option (ISer Sc) :=
  match optList (betaDims.map fun d => singleOn w (guardSeries D P env w (betaDimGuard S d))),
    optList (cutPairs.map fun ab => guardSeries D P env w (cutGuardAt S ab.1 ab.2)),
    optList (plusPairs.map fun ab => guardSeries D P env w (plusGuardAt S ab.1 ab.2)),
    optList (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map fun k =>
      singleOn w (residueSeries D P env w (betaForm S k))) with
  | some dimf, some cg, some pg, some rv =>
    match firstIdx (fun b => b) dimf with
    | none => none
    | some i =>
      let cells := combineSer w (cg ++ pg)
      if D % 2 == 0 && adjDistinct i cells then
        refinePieces (fun w' (fl : List Bool) =>
          match typeOf i fl with
          | some (i, j, k) =>
            envelopeT P w' ((I.weightAt i j k).map fun z =>
              dotS z (⟨IP.zero, ⟨D, 0, 0⟩⟩ :: ⟨IP.zero, ⟨D / 2, 0, 0⟩⟩ :: rv))
          | none => none) cells
      else none
  | _, _, _, _ => none

theorem intScoreSeries_choose_layer (D P : ℕ) (env : List IP) (w : ISpan) (g : Guard) (a b : GExpr) :
    intScoreSeries D P env w (.choose g a b) =
      chooseSeriesLayer D P env w g (fun w' => intScoreSeries D P env w' a)
        (fun w' => intScoreSeries D P env w' b) := by
  simp only [intScoreSeries, chooseSeriesLayer]

theorem intScoreSeries_sum_layer (D P : ℕ) (env : List IP) (w : ISpan) (lo hi : IExpr) (body : GExpr) :
    intScoreSeries D P env w (.sum lo hi body) =
      sumSeriesLayer D P env w lo hi (fun env' w' => intScoreSeries D P env' w' body) := by
  simp only [intScoreSeries, sumSeriesLayer]

/-- The body of the B0 template on a window: the tree branch by tables. -/
def bodyLookupT (I : BetaAIface) (S : BetaScheme) (D P : ℕ) (env : List IP) (w : ISpan) :
    Option (ISer Sc) :=
  chooseSeriesLayer D P env w (betaAboveGuard S) (fun w' => intScoreSeries D P env w' betaZeroE)
    (fun w' => chooseSeriesLayer D P env w' (betaWindowGuard S)
      (fun w'' => do
        let x ← intScoreSeries D P env w'' (betaAff (-2 * S.n) 0 0)
        let y ← treeLookupT I S D P env w''
        pure (mapPieces (fun (z : Sc × Sc) => z.1.add z.2) (IntEval.Tail.overlay x y)))
      (fun w'' => intScoreSeries D P env w'' (.scale (-1) (betaPoleExpr S))))

/-- `n` floor binders around the body (the first binder index is `7 - n`). -/
def bindLookupT (I : BetaAIface) (S : BetaScheme) (D P : ℕ) :
    ℕ → List IP → ISpan → Option (ISer Sc)
  | 0, env, w => bodyLookupT I S D P env w
  | n + 1, env, w =>
    sumSeriesLayer D P env w (.floor (betaForm S (Fin.ofNat 7 (6 - n))).toAffine)
      (.floor (betaForm S (Fin.ofNat 7 (6 - n))).toAffine) (bindLookupT I S D P n)

/-- The padded template's series by tables. -/
def tailSeriesL (I : BetaAIface) (S : BetaScheme) (D P : ℕ) (w : ISpan) : Option (ISer Sc) :=
  chooseSeriesLayer D P [] w (betaPadGuard (betaPadN S)) (bindLookupT I S D P 7 [])
    (bindLookupT I S D P 7 [])

/-- The lookup tail emitter: `Tail.tailEmitFastD` with the series by tables; the tail period `P`
is the caller's (no walk over the template). -/
def betaTailL (I : BetaAIface) (S : BetaScheme) (D P : ℕ) (X : ℚ) :
    Option (ℚ × ℚ × List RootTailTerm) :=
  let Pq : ℚ := (Max.max 1 P : ℕ)
  let U : ℚ := Max.max Pq (1 / X)
  match tailSeriesL I S D (Max.max 1 P) ⟨Pt.ofRat U, Pt.ofRat (U + Pq)⟩ with
  | none => (betaTemplateB0PadOf S).tailEmit X
  | some xs =>
    let ys := serQ D xs
    if TailCompiler.checkCover (U + Pq) U ys then
      (TailCompiler.traverse (TailCompiler.checkLeaf Pq) ys).map fun terms => (U, Pq, terms)
    else none

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
