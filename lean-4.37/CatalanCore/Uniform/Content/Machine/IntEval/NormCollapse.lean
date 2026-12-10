module

public import CatalanCore.Uniform.Content.Machine.IntEval.NormClosed
public import CatalanCore.Uniform.Content.Generic.UR.UmbralLambdaClosedGauss
import all CatalanCore.Uniform.Content.Generic.UR.UmbralLambdaClosedGauss

/-! # Fast ClosedExpr normalisation, N3: `collapseF`

`ClosedExpr.collapseDigammaGrids` tries every denominator `d` of an atom `1/d`; each try scans the
atom list (`find?`, then one `takePsiAtom` scan per grid point), which is quadratic.  `collapseF`
histograms the denominators once (sort, run-length), keeps only the `d` whose bucket holds at least
`phi d` atoms (a complete grid needs all `phi d` reduced fractions with denominator `d`), and runs
the existing `collapsePsiGrid` on those `d` only, largest first.  A skipped `d` is a skipped
optimisation, so value and well-formedness do not depend on the filter: `eval_collapseF`,
`collapseF_wf`.  Equality with `collapseDigammaGrids` is of value, not of the list.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

/-- Run-length encoding of a sorted list. -/
def rle : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs =>
    match rle xs with
    | [] => [(x, 1)]
    | (y, k) :: r => if Nat.beq x y then (y, k + 1) :: r else (x, 1) :: (y, k) :: r

/-- The denominators of the atoms with their multiplicities, ascending. -/
def denHist (xs : List (ℚ × ℚ)) : List (ℕ × ℕ) :=
  rle (sortBy (fun a b => Nat.ble a b) (xs.map fun t => t.1.den))

/-- Euler's phi by counting. -/
def tot (n : ℕ) : ℕ := ((List.range n).filter fun j => Nat.beq (Nat.gcd j n) 1).length

/-- The denominators worth a collapse attempt, largest first. -/
def gridCands (h : List (ℕ × ℕ)) : List ℕ :=
  h.reverse.filterMap fun p =>
    if decide (1 < p.1) && (Nat.beq p.1 2 || Nat.ble 2 p.2) && Nat.ble (tot p.1) p.2 then
      some p.1
    else none

/-- One merge walk over the key-sorted atoms: do they contain, in order, `(j / d, c)` for
`j = 1, ..., d - 1`, all with one coefficient `c`?  A pure test (the walk is a prefilter, never
read by a proof): it costs `n + d` Nat steps instead of the `d` list scans of `takePsiGrid`. -/
def gridWalk (d : ℕ) : List (ℚ × ℚ) → ℕ → Option ℚ → Bool
  | [], j, _ => decide (d ≤ j)
  | t :: ts, j, c =>
    if decide (d ≤ j) then true
    else
      let l := t.1.num.toNat * d
      let r := j * t.1.den
      if decide (l < r) then gridWalk d ts j c
      else if Nat.beq l r then
        match c with
        | none => gridWalk d ts (j + 1) (some t.2)
        | some c' => if decide (t.2 = c') then gridWalk d ts (j + 1) c else false
      else false

/-- Sort-and-merge every keyed list without reducing the psi arguments (they are already in
`(0, 1]` after `normF` or after a collapse); a Bool test falls back to `e` unchanged. -/
def cleanF (e : ClosedExpr) : ClosedExpr :=
  if allPosB e then
    { e with logs := mergeN e.logs, psi := mergeQ e.psi, psi1 := mergeQ e.psi1,
             logGamma := mergeQ e.logGamma }
  else e

theorem eval_cleanF (e : ClosedExpr) : (cleanF e).eval = e.eval := by
  unfold cleanF
  by_cases h : allPosB e = true
  · rw [if_pos h]
    obtain ⟨hp, hp1, hg⟩ := allPosB_spec h
    simp only [ClosedExpr.eval]
    rw [mergeN_eval, mergeQ_eval _ _ hp, mergeQ_eval _ _ hp1, mergeQ_eval _ _ hg]
  · rw [if_neg h]

theorem cleanF_wf {e : ClosedExpr} (he : e.WF) : (cleanF e).WF := by
  unfold cleanF
  by_cases h : allPosB e = true
  · rw [if_pos h]
    exact ⟨mergeN_pos _ he.1, mergeQ_pos _ he.2.1, mergeQ_pos _ he.2.2.1, mergeQ_pos _ he.2.2.2⟩
  · rw [if_neg h]; exact he

/-- The grid collapses of a cleaned expression: `collapsePsiGrid` on the denominators that pass
the histogram test and the walk, largest first.  Public, so a root's staged check needs no
`import all`. -/
def collapseStep (e0 : ClosedExpr) : ClosedExpr :=
  ((gridCands (denHist e0.psi)).filter fun d => gridWalk d e0.psi 1 none).foldl
    collapsePsiGrid e0

/-- The collapse of an expression whose psi arguments are already in `(0, 1]`: clean, collapse
the complete grids that pass the walk, clean. -/
def collapseN (e : ClosedExpr) : ClosedExpr := cleanF (collapseStep (cleanF e))

/-- The fast `ClosedExpr.collapseDigammaGrids`: `normF` first. -/
def collapseF (e : ClosedExpr) : ClosedExpr := collapseN (normF e)

theorem foldl_collapse_eval (ds : List ℕ) (f : ClosedExpr) :
    (ds.foldl collapsePsiGrid f).eval = f.eval := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => exact (ih (collapsePsiGrid f d)).trans (collapsePsiGrid_eval f d)

theorem foldl_collapse_wf (ds : List ℕ) (f : ClosedExpr) (hf : f.WF) :
    (ds.foldl collapsePsiGrid f).WF := by
  induction ds generalizing f with
  | nil => exact hf
  | cons d ds ih => exact ih (collapsePsiGrid f d) (collapsePsiGrid_wf f d hf)

theorem eval_collapseStep (e : ClosedExpr) : (collapseStep e).eval = e.eval :=
  foldl_collapse_eval _ _

theorem collapseStep_wf {e : ClosedExpr} (he : e.WF) : (collapseStep e).WF :=
  foldl_collapse_wf _ _ he

theorem eval_collapseN (e : ClosedExpr) : (collapseN e).eval = e.eval := by
  unfold collapseN
  rw [eval_cleanF, eval_collapseStep, eval_cleanF]

theorem collapseN_wf {e : ClosedExpr} (he : e.WF) : (collapseN e).WF :=
  cleanF_wf (collapseStep_wf (cleanF_wf he))

theorem eval_collapseF (e : ClosedExpr) : (collapseF e).eval = e.eval := by
  unfold collapseF
  rw [eval_collapseN, eval_normF]

theorem collapseF_wf {e : ClosedExpr} (he : e.WF) : (collapseF e).WF :=
  collapseN_wf (normF_wf he)

/-- Staged form for literal checks: the three stages of `collapseN e` in separate declarations. -/
theorem collapseN_eq_of {e e0 e1 e2 : ClosedExpr} (h0 : cleanF e = e0)
    (h1 : collapseStep e0 = e1) (h2 : cleanF e1 = e2) : collapseN e = e2 := by
  unfold collapseN
  rw [h0, h1, h2]

#print axioms eval_collapseN
#print axioms collapseN_wf
#print axioms eval_collapseF
#print axioms collapseF_wf

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm
