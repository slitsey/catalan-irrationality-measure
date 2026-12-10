module

public import CatalanCore.Uniform.Decay.Machine.Period.Lift

@[expose] public section

/-!# DF05 restated: the canonical route as closed forms (PERIOD-SPEC §3.5, §9.4)

`LegSpec` is a leg with closed-form endpoints, so a parameter box can be evaluated on it (endpoints move
with `x`). `legSpecs` is the computed route (rational clearance); `legs` is the old real-clearance semantic
definition, related to it by `legs_ofBox` (T29, `ofBox` only). `startRoute` is the unscored prefix from the
start place to a class's first place.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormScalarExpr ClosedFormEndpoint)

/-- A leg as closed forms (D050). -/
structure LegSpec (n : ℕ) where
  shape : LegShape
  start : ClosedFormComplexExpr n
  finish : ClosedFormComplexExpr n

noncomputable def LegSpec.at {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) : Leg :=
  ⟨l.shape, cpt x l.start, cpt x l.finish⟩

/-- The base point as a complex number (`none` is infinity). -/
noncomputable def BasePoint.atPoint {n : ℕ} (x : Fin n → ℝ) : BasePoint n → Option ℂ
  | .infinity => none
  | .finite v => some (cpt x v)

/-! ## The semantic route (kept) -/

/-- The route: the free choices the generator makes, fixed once per (curve, box). -/
structure LegChoice where
  clearance : ℝ
  rayDirection : ℂ

def orient (ccw : List Leg) (positive : Bool) : List Leg :=
  if positive then ccw else (ccw.map fun l => (⟨.chord, l.finish, l.start⟩ : Leg)).reverse

def squareLoop (w : ℂ) (r : ℝ) (positive : Bool) : List Leg :=
  let c : Fin 4 → ℂ := fun i =>
    w + r * (if i.1 = 0 then (1 + Complex.I) else if i.1 = 1 then (-1 + Complex.I)
      else if i.1 = 2 then (-1 - Complex.I) else (1 - Complex.I))
  orient ([0, 1, 2, 3].map fun i : Fin 4 => ⟨.chord, c i, c (i + 1)⟩) positive

def rectLoop (a b : ℝ) (r : ℝ) (positive : Bool) : List Leg :=
  let c : Fin 4 → ℂ := fun i =>
    if i.1 = 0 then ⟨b + r, r⟩ else if i.1 = 1 then ⟨a - r, r⟩
    else if i.1 = 2 then ⟨a - r, -r⟩ else ⟨b + r, -r⟩
  orient ([0, 1, 2, 3].map fun i : Fin 4 => ⟨.chord, c i, c (i + 1)⟩) positive

def excursions (cursor : ℂ) : List (List Leg) → List Leg
  | [] => []
  | loop :: rest =>
    (match loop.head? with
      | some l => [(⟨.chord, cursor, l.start⟩ : Leg)] ++ loop ++ [⟨.chord, l.start, cursor⟩]
      | none => []) ++ excursions cursor rest

noncomputable def IntrinsicSolvedCurveData.continuationLoop {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (r : ℝ) (k : Continuation) : Option (List Leg) :=
  match k.mark with
  | .place i => ((c.marking.places[i]?).bind fun p => p.base.atPoint x).map fun w =>
      squareLoop w r k.positive
  | .boundary l =>
    match (c.marking.boundaryLabels[l]?).bind fun si => c.form.supports[si]? with
    | none => none
    | some sp =>
      match sp.first, sp.last with
      | .finite a, .finite b => some (rectLoop (sturmScalarValue x a) (sturmScalarValue x b) r k.positive)
      | _, _ => none

/-- The legs of a period class (semantic, real clearance). -/
noncomputable def IntrinsicSolvedCurveData.legs {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) (ch : LegChoice) : PeriodClass → List Leg
  | .absolute a cs =>
    match (c.marking.places[a]?).bind fun p => p.base.atPoint x with
    | none => []
    | some z => excursions z (cs.filterMap fun k => c.continuationLoop x ch.clearance k)
  | .relative a b cs =>
    match (c.marking.places[a]?).bind fun p => p.base.atPoint x with
    | none => []
    | some z => excursions z (cs.filterMap fun k => c.continuationLoop x ch.clearance k) ++
      (match (c.marking.places[b]?).bind fun p => p.base.atPoint x with
        | some w => [⟨.chord, z, w⟩]
        | none => [⟨.ray, z, z⟩])

/-- A closed-form scalar at a rational parameter point. -/

def ratScalarAt {n : ℕ} (xm : Fin n → ℚ) (p : SturmScalarExpr n) : ℚ :=
  (p.map fun t => t.coeff * ((List.finRange n).map fun i => xm i ^ t.powers i).prod).sum

def BasePoint.atRat {n : ℕ} (xm : Fin n → ℚ) : BasePoint n → Option (ℚ × ℚ)
  | .infinity => none
  | .finite v => some (ratScalarAt xm v.realPart, ratScalarAt xm v.imagPart)

/-- The rational clearance of a box (P9): a quarter of the least max-norm distance between distinct finite
base points and finite support ends at the box midpoint (`1` if there are fewer than two). -/

def LegChoice.clearanceQ {n : ℕ} (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) : ℚ :=
  let xm : Fin n → ℚ := fun i => ((b.boxes i).lo + (b.boxes i).hi) / 2
  let pts : List (ℚ × ℚ) :=
    c.marking.places.toList.filterMap (fun p => p.base.atRat xm) ++
    c.form.supports.toList.flatMap (fun sp =>
      [sp.first, sp.last].filterMap fun e => match e with
        | .finite v => some (ratScalarAt xm v, (0 : ℚ))
        | _ => none)
  let dists : List ℚ := pts.flatMap fun p => pts.filterMap fun q =>
    if p = q then none else some (max |p.1 - q.1| |p.2 - q.2|)
  dists.foldl min 1 / 4

noncomputable def LegChoice.ofBox {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) : LegChoice :=
  ⟨((LegChoice.clearanceQ c b : ℚ) : ℝ), Complex.I⟩

/-! ## The computed route (D051, D110) -/

section Specs

variable {n : ℕ}

/-- `e + (a + b i)` for rational `a, b`. -/
def cexprAddConst (e : ClosedFormComplexExpr n) (a b : ℚ) : ClosedFormComplexExpr n :=
  ⟨e.realPart ++ [⟨a, fun _ => 0⟩], e.imagPart ++ [⟨b, fun _ => 0⟩]⟩

def cexprOfQ (a b : ℚ) : ClosedFormComplexExpr n := ⟨[⟨a, fun _ => 0⟩], [⟨b, fun _ => 0⟩]⟩

def orientSpec (ccw : List (LegSpec n)) (positive : Bool) : List (LegSpec n) :=
  if positive then ccw else (ccw.map fun l => (⟨.chord, l.finish, l.start⟩ : LegSpec n)).reverse

def squareLoopSpec (w : ClosedFormComplexExpr n) (r : ℚ) (positive : Bool) : List (LegSpec n) :=
  let c : List (ClosedFormComplexExpr n) :=
    [cexprAddConst w r r, cexprAddConst w (-r) r, cexprAddConst w (-r) (-r), cexprAddConst w r (-r)]
  orientSpec ((List.range 4).map fun i =>
    (⟨.chord, c.getD i w, c.getD ((i + 1) % 4) w⟩ : LegSpec n)) positive

def rectLoopSpec (a b : ClosedFormScalarExpr n) (r : ℚ) (positive : Bool) : List (LegSpec n) :=
  let c : List (ClosedFormComplexExpr n) :=
    [⟨b ++ [⟨r, fun _ => 0⟩], [⟨r, fun _ => 0⟩]⟩, ⟨a ++ [⟨-r, fun _ => 0⟩], [⟨r, fun _ => 0⟩]⟩,
     ⟨a ++ [⟨-r, fun _ => 0⟩], [⟨-r, fun _ => 0⟩]⟩, ⟨b ++ [⟨r, fun _ => 0⟩], [⟨-r, fun _ => 0⟩]⟩]
  orientSpec ((List.range 4).map fun i =>
    (⟨.chord, c.getD i (cexprOfQ 0 0), c.getD ((i + 1) % 4) (cexprOfQ 0 0)⟩ : LegSpec n)) positive

def excursionsSpec (cursor : ClosedFormComplexExpr n) : List (List (LegSpec n)) → List (LegSpec n)
  | [] => []
  | loop :: rest =>
    (match loop.head? with
      | some l => [(⟨.chord, cursor, l.start⟩ : LegSpec n)] ++ loop ++ [⟨.chord, l.start, cursor⟩]
      | none => []) ++ excursionsSpec cursor rest

def IntrinsicSolvedCurveData.continuationLoopSpec (c : IntrinsicSolvedCurveData n) (r : ℚ)
    (k : Continuation) : Option (List (LegSpec n)) :=
  match k.mark with
  | .place i => (c.marking.places[i]?).bind fun p => match p.base with
      | .finite w => some (squareLoopSpec w r k.positive)
      | .infinity => none
  | .boundary l =>
    match (c.marking.boundaryLabels[l]?).bind fun si => c.form.supports[si]? with
    | none => none
    | some sp =>
      match sp.first, sp.last with
      | .finite a, .finite b => some (rectLoopSpec a b r k.positive)
      | _, _ => none

/-- The base point of place `i`, if the place exists. -/
def IntrinsicSolvedCurveData.placeBase? (c : IntrinsicSolvedCurveData n) (i : ℕ) : Option (BasePoint n) :=
  match c.marking.places[i]? with
  | some pl => some pl.base
  | none => none

/-- The finite base point of place `i` as a closed form. -/
def IntrinsicSolvedCurveData.placeFinite? (c : IntrinsicSolvedCurveData n) (i : ℕ) :
    Option (ClosedFormComplexExpr n) :=
  match c.placeBase? i with
  | some (BasePoint.finite w) => some w
  | _ => none

/-- The canonical route per class, computed (D051): same excursion and loop shapes as `legs`. -/
def IntrinsicSolvedCurveData.legSpecs (c : IntrinsicSolvedCurveData n) (r : ℚ) :
    PeriodClass → List (LegSpec n)
  | .absolute a cs =>
    match c.placeFinite? a with
    | some z => excursionsSpec z (cs.filterMap fun k => c.continuationLoopSpec r k)
    | none => []
  | .relative a b cs =>
    match c.placeFinite? a with
    | some z => excursionsSpec z (cs.filterMap fun k => c.continuationLoopSpec r k) ++
      (match c.placeFinite? b with
        | some w => [⟨.chord, z, w⟩]
        | none => [⟨.ray, z, z⟩])
    | none => []

/-- The prefix legs from the start place to the class's first place, unscored (D071); empty when equal. -/
def IntrinsicSolvedCurveData.startRoute (c : IntrinsicSolvedCurveData n) (cls : PeriodClass) :
    List (LegSpec n) :=
  let first := match cls with | .relative a _ _ => a | .absolute a _ => a
  match c.placeFinite? c.marking.startPlace, c.placeFinite? first with
  | some s, some w =>
    if (BasePoint.finite s).sameAs (BasePoint.finite w) then [] else [⟨.chord, s, w⟩]
  | _, _ => []

/-- The legs of a class at a rational clearance, as a list of `Leg` (D110). -/
noncomputable def IntrinsicSolvedCurveData.legsQ (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ)
    (r : ℚ) (cls : PeriodClass) : List Leg :=
  (c.legSpecs r cls).map (·.at x)

/-! ### T29: the semantic route is the computed route (`ofBox` only)

Every closed form is evaluated at `x` by `cpt`; each loop, excursion and leg of the computed route is the
semantic one with `cpt` applied (rational clearance `r` read as the real `(r : ℝ)`). -/

theorem sturmScalarValue_append' (θ : Fin n → ℝ) (p q : ClosedFormScalarExpr n) :
    sturmScalarValue θ (p ++ q) = sturmScalarValue θ p + sturmScalarValue θ q := by
  simp [sturmScalarValue, CandidatePolynomial.eval]

theorem sturmScalarValue_const' (θ : Fin n → ℝ) (a : ℚ) :
    sturmScalarValue θ [⟨a, fun _ => 0⟩] = (a : ℝ) := by
  simp [sturmScalarValue, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]

theorem cpt_cexprAddConst (x : Fin n → ℝ) (e : ClosedFormComplexExpr n) (a b : ℚ) :
    cpt x (cexprAddConst e a b) = ⟨(cpt x e).re + (a : ℝ), (cpt x e).im + (b : ℝ)⟩ := by
  simp [cpt, cexprAddConst, sturmScalarValue_append', sturmScalarValue_const']

theorem cpt_cexprOfQ (x : Fin n → ℝ) (a b : ℚ) : cpt x (cexprOfQ a b) = ⟨(a : ℝ), (b : ℝ)⟩ := by
  simp [cpt, cexprOfQ, sturmScalarValue_const']

theorem orient_spec (x : Fin n → ℝ) (ccw : List (LegSpec n)) (pos : Bool) :
    orient (ccw.map (·.at x)) pos = (orientSpec ccw pos).map (·.at x) := by
  unfold orient orientSpec
  split_ifs <;> simp [List.map_reverse, Function.comp_def, LegSpec.at]

theorem squareLoop_spec (x : Fin n → ℝ) (W : ClosedFormComplexExpr n) (r : ℚ) (pos : Bool) :
    squareLoop (cpt x W) (r : ℝ) pos = (squareLoopSpec W r pos).map (·.at x) := by
  unfold squareLoop squareLoopSpec
  rw [← orient_spec]
  refine congrArg (fun L => orient L pos) ?_
  simp [List.range_succ, LegSpec.at, cpt_cexprAddConst]
  simp [Complex.ext_iff]

theorem rectLoop_spec (x : Fin n → ℝ) (a b : ClosedFormScalarExpr n) (r : ℚ) (pos : Bool) :
    rectLoop (sturmScalarValue x a) (sturmScalarValue x b) (r : ℝ) pos =
      (rectLoopSpec a b r pos).map (·.at x) := by
  unfold rectLoop rectLoopSpec
  rw [← orient_spec]
  simp [List.range_succ, LegSpec.at, cpt, cexprOfQ, sturmScalarValue_append', sturmScalarValue_const', sub_eq_add_neg]

theorem excursions_spec (x : Fin n → ℝ) (W : ClosedFormComplexExpr n) (loops : List (List (LegSpec n))) :
    excursions (cpt x W) (loops.map fun l => l.map (·.at x)) = (excursionsSpec W loops).map (·.at x) := by
  induction loops with
  | nil => simp [excursions, excursionsSpec]
  | cons l rest ih =>
    simp only [List.map_cons, excursions, excursionsSpec, List.map_append, ih]
    congr 1
    cases l <;> simp [LegSpec.at]

theorem placeAt_eq (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ) (i : ℕ) :
    ((c.marking.places[i]?).bind fun p => p.base.atPoint x) = (c.placeFinite? i).map (cpt x) := by
  unfold IntrinsicSolvedCurveData.placeFinite? IntrinsicSolvedCurveData.placeBase?
  cases h : c.marking.places[i]? with
  | none => rfl
  | some pl => cases hb : pl.base <;> simp [hb, BasePoint.atPoint]

theorem continuationLoop_spec (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ) (r : ℚ) (k : Continuation) :
    c.continuationLoop x (r : ℝ) k = (c.continuationLoopSpec r k).map fun l => l.map (·.at x) := by
  unfold IntrinsicSolvedCurveData.continuationLoop IntrinsicSolvedCurveData.continuationLoopSpec
  cases hm : k.mark with
  | place i =>
    simp only
    cases h : c.marking.places[i]? with
    | none => simp
    | some pl =>
      cases hb : pl.base with
      | infinity => simp [hb, BasePoint.atPoint]
      | finite w => simp [hb, BasePoint.atPoint, squareLoop_spec]
  | boundary l =>
    simp only
    cases h : (c.marking.boundaryLabels[l]?).bind fun si => c.form.supports[si]? with
    | none => simp
    | some sp =>
      simp only
      cases hf : sp.first <;> cases hl : sp.last <;> simp [rectLoop_spec]

theorem filterMap_loops (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ) (r : ℚ) (cs : List Continuation) :
    cs.filterMap (fun k => c.continuationLoop x (r : ℝ) k) =
      (cs.filterMap fun k => c.continuationLoopSpec r k).map fun l => l.map (·.at x) := by
  induction cs with
  | nil => rfl
  | cons k rest ih =>
    rw [List.filterMap_cons, List.filterMap_cons, continuationLoop_spec]
    cases c.continuationLoopSpec r k <;> simp [ih]

/-- T29: the semantic legs under the route of a box are the computed legs (`ofBox` only). -/
theorem legs_ofBox (c : IntrinsicSolvedCurveData n) (b : CertifiedParameters n) (x : Fin n → ℝ)
    (cls : PeriodClass) :
    c.legs x (LegChoice.ofBox c b) cls = c.legsQ x (LegChoice.clearanceQ c b) cls := by
  have hr : (LegChoice.ofBox c b).clearance = ((LegChoice.clearanceQ c b : ℚ) : ℝ) := rfl
  have hd : (LegChoice.ofBox c b).rayDirection = Complex.I := rfl
  generalize LegChoice.clearanceQ c b = r at hr ⊢
  unfold IntrinsicSolvedCurveData.legs IntrinsicSolvedCurveData.legsQ IntrinsicSolvedCurveData.legSpecs
  cases cls with
  | absolute a cs =>
    simp only [placeAt_eq, hr]
    cases h : c.placeFinite? a with
    | none => simp
    | some W => simp [h, filterMap_loops, excursions_spec]
  | relative a b' cs =>
    simp only [placeAt_eq, hr, hd]
    cases h : c.placeFinite? a with
    | none => simp
    | some W =>
      cases h' : c.placeFinite? b' with
      | none =>
        simp [h, h', filterMap_loops, excursions_spec]
        simp [LegSpec.at]
      | some V =>
        simp [h, h', filterMap_loops, excursions_spec]
        simp [LegSpec.at]

/-- The start place's base point as a closed form, if finite. -/
def IntrinsicSolvedCurveData.placeSelector (c : IntrinsicSolvedCurveData n) (i : ℕ) :
    Option (PlaceSelector n) := (c.marking.places[i]?).map (·.selector)

noncomputable def IntrinsicSolvedCurveData.baseAt (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ)
    (i : ℕ) : Option ℂ := (c.marking.places[i]?).bind fun p => p.base.atPoint x

/-- The start constants (D112). -/
noncomputable def IntrinsicSolvedCurveData.startFprime (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) : ℂ := c.form.derivativeConstant.value x

noncomputable def IntrinsicSolvedCurveData.startF (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) : ℂ := c.form.phaseConstant.value x

end Specs

end CatalanCore.Uniform.Decay.Machine
