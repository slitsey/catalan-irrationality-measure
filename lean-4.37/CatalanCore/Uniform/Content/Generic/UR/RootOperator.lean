module

public import CatalanCore.Uniform.Content.Generic.UR.ClosedExpr
public import CatalanCore.Uniform.Content.Generic.UR.DensityTailNorm

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- One affine inequality, read strictly or weakly. -/
structure RootAtom where
  slope : ℚ
  intercept : ℚ
  strict : Bool

def RootAtom.evalQ (g : RootAtom) (v : ℚ) : ℚ :=
  g.slope * v + g.intercept

def RootAtom.holds (g : RootAtom) (x : ℝ) : Prop :=
  if g.strict then 0 < (g.slope : ℝ) * x + g.intercept
  else 0 ≤ (g.slope : ℝ) * x + g.intercept

def RootAtom.side (g : RootAtom) (v : ℚ) (right : Bool) : Bool :=
  let val := g.evalQ v
  let slope := if right then g.slope else -g.slope
  decide (0 < val) ||
    (decide (val = 0) && (decide (0 < slope) ||
      (decide (slope = 0) && !g.strict)))

def rootGuard (G : List RootAtom) (x : ℝ) : Prop :=
  ∀ g ∈ G, g.holds x

def rootSide (G : List RootAtom) (v : ℚ) (right : Bool) : Bool :=
  G.all (fun g => g.side v right)

def rootMult (G : List RootAtom) (v : ℚ) : ℕ :=
  (G.map fun g => if g.slope ≠ 0 ∧ g.evalQ v = 0 then 1 else 0).sum

def rootDelta (G : List RootAtom) (v : ℚ) : ℤ :=
  (if rootSide G v false then 1 else 0) -
    (if rootSide G v true then 1 else 0)

/-- Each atom contributes its own root with the reciprocal multiplicity. -/
def rootTerms (G : List RootAtom) : List (ℚ × ℚ) :=
  G.filterMap fun g =>
    if g.slope = 0 then none
    else
      let v := -g.intercept / g.slope
      let δ := rootDelta G v
      if δ = 0 then none else some (v, (δ : ℚ) / (rootMult G v : ℚ))

def rootSum (G : List RootAtom) (prim : ℚ → ℚ) : ℚ :=
  ((rootTerms G).map fun vw => vw.2 * prim vw.1).sum

/-- An endpoint contribution on a guard conjunction with cached finite bounds. -/
def rootSumInterval (lower upper : ℚ) (prim : ℚ → ℚ) : ℚ :=
  if lower < upper then prim upper - prim lower else 0

/-- An exact fraction used before the final reduction. Evaluator denominators are positive. -/
structure RootFraction where
  num : ℤ
  den : ℤ
  deriving DecidableEq, Repr

def RootFraction.ofRat (x : ℚ) : RootFraction := ⟨x.num, x.den⟩

def RootFraction.toRat (x : RootFraction) : ℚ := Rat.divInt x.num x.den

def RootFraction.neg (x : RootFraction) : RootFraction := ⟨-x.num, x.den⟩

def RootFraction.add (a b : RootFraction) : RootFraction :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def RootFraction.sub (a b : RootFraction) : RootFraction := a.add b.neg

def RootFraction.mul (a b : RootFraction) : RootFraction :=
  ⟨a.num * b.num, a.den * b.den⟩

def RootFraction.scale (a : RootFraction) (n : ℤ) : RootFraction := ⟨a.num * n, a.den⟩

def RootFraction.inv (a : RootFraction) : RootFraction :=
  if a.num = 0 then ⟨0, 1⟩
  else if a.num < 0 then ⟨-a.den, -a.num⟩ else ⟨a.den, a.num⟩

def RootFraction.reduced (x : RootFraction) : RootFraction :=
  if x.den = 0 then ⟨0, 1⟩
  else
    let g : ℤ := x.num.natAbs.gcd x.den.natAbs
    let d := if x.den < 0 then -g else g
    ⟨x.num / d, x.den / d⟩

def RootFraction.lt (a b : RootFraction) : Bool :=
  decide (a.num * b.den < b.num * a.den)

def RootFraction.max (a b : RootFraction) : RootFraction := if a.lt b then b else a

/-- Add one family of unreduced fractions using a shared integer denominator. -/
def RootFraction.sumRaw (xs : List RootFraction) : RootFraction :=
  let den := xs.foldl (fun d x => d.lcm x.den.natAbs) (1 : ℕ)
  let num := xs.foldl (fun n x => n + x.num * ((den : ℤ) / x.den)) 0
  (⟨num, den⟩ : RootFraction).reduced

/-- Guard coefficients expressed over the same positive scale. -/
structure RootIntAtom where
  slope : ℤ
  intercept : ℤ
  strict : Bool

structure RootIntInterval where
  lower : RootFraction
  upper : RootFraction

def RootIntInterval.live (i : RootIntInterval) : Bool := i.lower.lt i.upper

/-- Intersect with one guard, including a constant strict or weak test. -/
def RootIntInterval.restrict (i : RootIntInterval) (g : RootIntAtom) : RootIntInterval :=
  if 0 < g.slope then
    let root : RootFraction := ⟨-g.intercept, g.slope⟩
    if i.lower.lt root then { i with lower := root } else i
  else if g.slope < 0 then
    let root : RootFraction := ⟨g.intercept, -g.slope⟩
    if root.lt i.upper then { i with upper := root } else i
  else if decide (g.intercept < 0) || (g.strict && decide (g.intercept = 0)) then
    { i with upper := i.lower }
  else i

def RootIntInterval.endpointTerms (i : RootIntInterval)
    (prim : RootFraction → RootFraction) : List RootFraction :=
  if i.live then [prim i.upper, (prim i.lower).neg] else []

/-- The five reciprocal coefficients, with the shift measured in length units. -/
structure RootTailTerm where
  guards : List RootAtom
  coeff : TailCoefficients

def RootTailTerm.c1 (t : RootTailTerm) (v : ℚ) : ℚ :=
  -t.coeff.aConst + t.coeff.aLin * v - t.coeff.bLin / 2 + t.coeff.bQuad * v

def RootTailTerm.c2 (t : RootTailTerm) (v : ℚ) : ℚ :=
  -(t.coeff.bConst - t.coeff.bLin * v + t.coeff.bQuad * v ^ 2) / 2

def rootTailSimple (ts : List RootTailTerm) : ℚ :=
  (ts.map fun t => rootSum t.guards t.c1).sum

def rootTailExpr (P : ℚ) (ts : List RootTailTerm) : ClosedExpr :=
  let terms := ts.flatMap fun t => (rootTerms t.guards).map fun vw =>
    ((vw.1 / P, -vw.2 * t.c1 vw.1 / P),
      (vw.1 / P, vw.2 * t.c2 vw.1 / P ^ 2))
  ⟨0, [], terms.map Prod.fst, terms.map Prod.snd, []⟩

noncomputable def rootTailIntegrand (U P : ℚ) (ts : List RootTailTerm) (u : ℝ) : ℝ := by
  classical
  let q : ℝ := (P : ℝ) * ((⌊(u - (U : ℝ)) / (P : ℝ)⌋ : ℤ) : ℝ)
  exact (ts.map fun t =>
    if rootGuard t.guards (u - q) then t.coeff.eval q (u - q) / u ^ 2 else 0).sum

end CatalanCore.Uniform.Content.Generic.UR
