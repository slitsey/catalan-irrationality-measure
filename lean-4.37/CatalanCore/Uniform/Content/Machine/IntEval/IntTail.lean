module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailFloor

/-! # Integer evaluator, IE8: the tail compiler

`intScoreSeries D P env s E` is the integer twin of `TailCompiler.scoreSeries P env s E`.  Environment
entries are integer-valued polynomials at scale 1, scores live at the tail denominator `D`, spans are
integer points.  `intScoreSeries_eq` : whenever it returns `some xs`, the plain compiler returns the
plain image of `xs`, for every positive `D` (it returns `none`, never a wrong value, when `D` does not
fit: every division is checked exact).  `tailEmitFastD D` runs it and falls back to `GExpr.tailEmit`
on `none`; `tailEmitFastD_eq : tailEmitFastD D = GExpr.tailEmit`.  `D` is taken from the caller, as
for the head: no walk over the template is ever needed to pick it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

open CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-! ### Definitions -/

def integerSeries (D : ℕ) (P : ℕ) (env : List IP) (s : ISpan) : IExpr → Option (ISer IP)
  | .coefficient a => (indexPoly env a).map (onePiece s)
  | .floor a => do
    let (b, c, d) ← floorData D (P : ℤ) env a
    pure (floorSeries D s b c d)
  | .add a b => do
    let xs ← integerSeries D P env s a
    let ys ← integerSeries D P env s b
    pure (mapPieces (fun (x, y) => x.add y) (overlay xs ys))
  | .neg a => (integerSeries D P env s a).map (mapPieces IP.neg)
  | .mul a b => do
    let xs ← integerSeries D P env s a
    let ys ← integerSeries D P env s b
    refinePieces (fun w (x, y) => (x.mul y).map (onePiece w)) (overlay xs ys)
  | .mod a m => do
    let xs ← integerSeries D P env s a
    refinePieces (fun w p => (modPoly m p).map (onePiece w)) xs

def guardScore (D : ℕ) (env : List IP) (a : Affine) : Option Sc := do
  let b ← coeffPoly D env a.intercept
  let c ← coeffPoly D env a.slope
  match a.coord with
  | .physical => pure ⟨b, c⟩
  | .reciprocal => pure ⟨c, b⟩

def guardSeries (D : ℕ) (P : ℕ) (env : List IP) (s : ISpan) : Guard → Option (ISer Bool)
  | .affine a strict => do
    let z ← guardScore D env a
    (z.signs (P : ℤ)).decisions s strict
  | .integer a b strict => do
    let xs ← integerSeries D P env s a
    let ys ← integerSeries D P env s b
    refinePieces (fun w (x, y) => (polySigns (y.sub x)).decisions w strict) (overlay xs ys)
  | .and a b => do
    let xs ← guardSeries D P env s a
    let ys ← guardSeries D P env s b
    pure (mapPieces (fun (x, y) => x && y) (overlay xs ys))
  | .or a b => do
    let xs ← guardSeries D P env s a
    let ys ← guardSeries D P env s b
    pure (mapPieces (fun (x, y) => x || y) (overlay xs ys))
  | .not a => (guardSeries D P env s a).map (mapPieces (!·))

def sumSeries {α : Type} (s : ISpan) (f : α → Option (ISer Sc)) : List α → Option (ISer Sc)
  | [] => some (onePiece s Sc.zero)
  | a :: as => do
    let xs ← f a
    let ys ← sumSeries s f as
    pure (mapPieces (fun (x, y) => x.add y) (overlay xs ys))

def residueSeries (D : ℕ) (P : ℕ) (env : List IP) (s : ISpan) (a : ReciprocalAffine) :
    Option (ISer Sc) := do
  let (b, c, d) ← floorData D (P : ℤ) env a.toAffine
  pure (mapPieces (fun p => ⟨⟨c, 0, 0⟩, ⟨b - p.c * (D : ℤ), -((P : ℤ) * c), 0⟩⟩)
    (floorSeries D s b c d))

def chooseExtreme (P : ℕ) (s : ISpan) (maximum : Bool) (a b : Sc) : Option (ISer Sc) :=
  (((a.sub b).signs (P : ℤ)).decisions s false).map
    (mapPieces (fun first => if first == maximum then a else b))

def intScoreSeries (D : ℕ) (P : ℕ) (env : List IP) (s : ISpan) : GExpr → Option (ISer Sc)
  | .affine a b _ => do
    pure (onePiece s ⟨← coeffPoly D env a, ← coeffPoly D env b⟩)
  | .integer a => (integerSeries D P env s a).map
      (mapPieces (fun p => ⟨⟨p.c * (D : ℤ), p.l * (D : ℤ), p.q * (D : ℤ)⟩, IP.zero⟩))
  | .add a b => do
    let xs ← intScoreSeries D P env s a
    let ys ← intScoreSeries D P env s b
    pure (mapPieces (fun (x, y) => x.add y) (overlay xs ys))
  | .scale c a => do
    let xs ← intScoreSeries D P env s a
    TailCompiler.traverse (fun p => (p.val.scaleQ c).map fun v => (⟨p.span, v⟩ : IPc Sc)) xs
  | .indexScale c a => do
    let f ← indexPoly env c
    let xs ← intScoreSeries D P env s a
    refinePieces (fun w z => (Sc.indexScale f z).map (onePiece w)) xs
  | .choose g a b => do
    let xs ← guardSeries D P env s g
    refinePieces (fun w takeYes =>
      if takeYes then intScoreSeries D P env w a else intScoreSeries D P env w b) xs
  | .min a b => do
    let xs ← intScoreSeries D P env s a
    let ys ← intScoreSeries D P env s b
    refinePieces (fun w (x, y) => chooseExtreme P w false x y) (overlay xs ys)
  | .max a b => do
    let xs ← intScoreSeries D P env s a
    let ys ← intScoreSeries D P env s b
    refinePieces (fun w (x, y) => chooseExtreme P w true x y) (overlay xs ys)
  | .sum lo hi body => do
    let xs ← integerSeries D P env s lo
    let ys ← integerSeries D P env s hi
    refinePieces (fun w (a, b) => do
      let (l, d) ← a.readShift
      let (r, e) ← b.readShift
      if d ≠ e then none else
        sumSeries w (fun k : ℤ => intScoreSeries D P (⟨k, d, 0⟩ :: env) w body)
          (GExpr.indices l r))
      (overlay xs ys)
  | .labels order body =>
    sumSeries s (fun k : ℤ => intScoreSeries D P (⟨k, 0, 0⟩ :: env) s body) order
  | .residue a => residueSeries D P env s a
termination_by structural E => E -- kernel-ok: explicit structural recursion on GExpr

/-! ### Correspondence -/

section lemmas

variable {D : ℕ}

theorem traverse_pure {A B : Type} (f : A → B) :
    ∀ L : List A, TailCompiler.traverse (fun x => some (f x)) L = some (L.map f)
  | [] => rfl
  | a :: as => by
    simp only [TailCompiler.traverse, traverse_pure f as, bind, Option.bind, pure, List.map_cons]

theorem integerSeries_eq (hD : 0 < D) (P : ℕ) :
    ∀ (e : IExpr) (env : List IP) (s : ISpan), s.Ok → ∀ xs,
      integerSeries D P env s e = some xs →
      SerOk xs ∧ TailCompiler.integerSeries (P : ℚ) (env.map (IP.toPoly 1)) s.toSpan e =
        some (ser (IP.toPoly 1) xs)
  | .coefficient a, env, s, hs, xs, h => by
    simp only [integerSeries] at h
    cases hi : indexPoly env a with
    | none => simp [hi] at h
    | some p =>
      simp only [hi, Option.map_some] at h
      have := Option.some.inj h
      subst this
      refine ⟨onePiece_ok _ _ hs, ?_⟩
      simp only [TailCompiler.integerSeries, indexPoly_eq env a p hi, Option.map_some]
      rfl
  | .floor a, env, s, hs, xs, h => by
    simp only [integerSeries] at h
    cases hf : floorData D (P : ℤ) env a with
    | none => simp [hf, bind, Option.bind] at h
    | some t =>
      obtain ⟨B, C, d⟩ := t
      simp only [hf, bind, Option.bind, pure] at h
      have := Option.some.inj h
      subst this
      obtain ⟨h1, h2⟩ := floorSeries_eq hD hs B C d
      refine ⟨h1, ?_⟩
      simp only [TailCompiler.integerSeries, floorData_eq hD P env a hf, bind, Option.bind, pure, h2]
  | .add a b, env, s, hs, xs, h => by
    simp only [integerSeries] at h
    cases h1 : integerSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : integerSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        obtain ⟨o1, e1⟩ := integerSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := integerSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (IP.toPoly 1) (IP.toPoly 1) x y o1 o2
        refine ⟨mapPieces_ok _ _ ov1, ?_⟩
        simp only [TailCompiler.integerSeries, e1, e2, bind, Option.bind, pure]
        rw [mapPieces_ser (fun (p : IP × IP) => p.1.add p.2)
          (fun (p : TailCompiler.Poly × TailCompiler.Poly) => p.1.add p.2)
          (Prod.map (IP.toPoly 1) (IP.toPoly 1)) (IP.toPoly 1)
          (fun p => IP.toPoly_add 1 p.1 p.2) _, ov2]
  | .neg a, env, s, hs, xs, h => by
    simp only [integerSeries] at h
    cases h1 : integerSeries D P env s a with
    | none => simp [h1] at h
    | some x =>
      simp only [h1, Option.map_some] at h
      have := Option.some.inj h
      subst this
      obtain ⟨o1, e1⟩ := integerSeries_eq hD P a env s hs x h1
      refine ⟨mapPieces_ok _ _ o1, ?_⟩
      simp only [TailCompiler.integerSeries, e1, Option.map_some]
      rw [mapPieces_ser IP.neg (TailCompiler.Poly.scale (-1)) (IP.toPoly 1) (IP.toPoly 1)
        (fun p => IP.toPoly_neg 1 p) x]
  | .mul a b, env, s, hs, xs, h => by
    simp only [integerSeries] at h
    cases h1 : integerSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : integerSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind] at h
        obtain ⟨o1, e1⟩ := integerSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := integerSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (IP.toPoly 1) (IP.toPoly 1) x y o1 o2
        obtain ⟨r1, r2⟩ := refinePieces_ser (Prod.map (IP.toPoly 1) (IP.toPoly 1)) (IP.toPoly 1)
          (fun w (p : IP × IP) => (p.1.mul p.2).map (onePiece w))
          (fun w (p : TailCompiler.Poly × TailCompiler.Poly) =>
            (p.1.mul p.2).map (TailCompiler.onePiece w))
          (by
            intro w p r hw hr
            cases hm : p.1.mul p.2 with
            | none => simp [hm] at hr
            | some q =>
              simp only [hm, Option.map_some] at hr
              have := Option.some.inj hr
              subst this
              refine ⟨onePiece_ok _ _ hw, ?_⟩
              have e := IP.toPoly_mul Nat.one_pos Nat.one_pos hm
              simp only [Nat.one_mul] at e
              simp only [Prod.map, e, Option.map_some]
              rfl)
          _ ov1 xs h
        refine ⟨r1, ?_⟩
        simp only [TailCompiler.integerSeries, e1, e2, bind, Option.bind]
        rw [← ov2]
        exact r2
  | .mod a m, env, s, hs, xs, h => by
    simp only [integerSeries] at h
    cases h1 : integerSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      simp only [h1, bind, Option.bind] at h
      obtain ⟨o1, e1⟩ := integerSeries_eq hD P a env s hs x h1
      obtain ⟨r1, r2⟩ := refinePieces_ser (IP.toPoly 1) (IP.toPoly 1)
        (fun w (p : IP) => (modPoly m p).map (onePiece w))
        (fun w (p : TailCompiler.Poly) => (TailCompiler.modPoly m p).map (TailCompiler.onePiece w))
        (by
          intro w p r hw hr
          cases hm : modPoly m p with
          | none => simp [hm] at hr
          | some q =>
            simp only [hm, Option.map_some] at hr
            have := Option.some.inj hr
            subst this
            refine ⟨onePiece_ok _ _ hw, ?_⟩
            simp only [modPoly_eq m hm, Option.map_some]
            rfl)
        x o1 xs h
      refine ⟨r1, ?_⟩
      simp only [TailCompiler.integerSeries, e1, bind, Option.bind]
      exact r2

theorem guardScore_eq (hD : 0 < D) (env : List IP) (a : Affine) {z : Sc}
    (h : guardScore D env a = some z) :
    TailCompiler.guardScore (env.map (IP.toPoly 1)) a = some (z.toScore D) := by
  unfold guardScore at h
  cases hb : coeffPoly D env a.intercept with
  | none => simp [hb, bind, Option.bind] at h
  | some b =>
    cases hc : coeffPoly D env a.slope with
    | none => simp [hb, hc, bind, Option.bind] at h
    | some c =>
      simp only [hb, hc, bind, Option.bind] at h
      unfold TailCompiler.guardScore
      rw [coeffPoly_eq hD env _ hb, coeffPoly_eq hD env _ hc]
      cases hco : a.coord with
      | physical =>
        rw [hco] at h
        simp only [pure] at h
        have := Option.some.inj h
        subst this
        simp [Sc.toScore, pure]
      | reciprocal =>
        rw [hco] at h
        simp only [pure] at h
        have := Option.some.inj h
        subst this
        simp [Sc.toScore, pure]

theorem guardSeries_eq (hD : 0 < D) (P : ℕ) :
    ∀ (g : Guard) (env : List IP) (s : ISpan), s.Ok → ∀ xs,
      guardSeries D P env s g = some xs →
      SerOk xs ∧ TailCompiler.guardSeries (P : ℚ) (env.map (IP.toPoly 1)) s.toSpan g =
        some (ser id xs)
  | .affine a strict, env, s, hs, xs, h => by
    simp only [guardSeries] at h
    cases hz : guardScore D env a with
    | none => simp [hz, bind, Option.bind] at h
    | some z =>
      simp only [hz, bind, Option.bind] at h
      obtain ⟨o, e⟩ := decisions_ser hD (z.signs (P : ℤ)) hs strict xs h
      refine ⟨o, ?_⟩
      simp only [TailCompiler.guardSeries, guardScore_eq hD env a hz, bind, Option.bind]
      rw [Sc.signs_eq hD P z] at e
      exact e
  | .integer a b strict, env, s, hs, xs, h => by
    simp only [guardSeries] at h
    cases h1 : integerSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : integerSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind] at h
        obtain ⟨o1, e1⟩ := integerSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := integerSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (IP.toPoly 1) (IP.toPoly 1) x y o1 o2
        obtain ⟨r1, r2⟩ := refinePieces_ser (Prod.map (IP.toPoly 1) (IP.toPoly 1)) id
          (fun w (p : IP × IP) => (polySigns (p.2.sub p.1)).decisions w strict)
          (fun w (p : TailCompiler.Poly × TailCompiler.Poly) =>
            (TailCompiler.polySigns (p.2.sub p.1)).decisions w strict)
          (by
            intro w p r hw hr
            obtain ⟨o, e⟩ := decisions_ser Nat.one_pos (polySigns (p.2.sub p.1)) hw strict r hr
            refine ⟨o, ?_⟩
            rw [polySigns_eq Nat.one_pos, IP.toPoly_sub] at e
            exact e)
          _ ov1 xs h
        refine ⟨r1, ?_⟩
        simp only [TailCompiler.guardSeries, e1, e2, bind, Option.bind]
        rw [← ov2]
        exact r2
  | .and a b, env, s, hs, xs, h => by
    simp only [guardSeries] at h
    cases h1 : guardSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : guardSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        obtain ⟨o1, e1⟩ := guardSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := guardSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser id id x y o1 o2
        refine ⟨mapPieces_ok _ _ ov1, ?_⟩
        simp only [TailCompiler.guardSeries, e1, e2, bind, Option.bind, pure]
        rw [mapPieces_ser (fun (p : Bool × Bool) => p.1 && p.2)
          (fun (p : Bool × Bool) => p.1 && p.2) (Prod.map id id) id (fun p => rfl) _, ov2]
  | .or a b, env, s, hs, xs, h => by
    simp only [guardSeries] at h
    cases h1 : guardSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : guardSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        obtain ⟨o1, e1⟩ := guardSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := guardSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser id id x y o1 o2
        refine ⟨mapPieces_ok _ _ ov1, ?_⟩
        simp only [TailCompiler.guardSeries, e1, e2, bind, Option.bind, pure]
        rw [mapPieces_ser (fun (p : Bool × Bool) => p.1 || p.2)
          (fun (p : Bool × Bool) => p.1 || p.2) (Prod.map id id) id (fun p => rfl) _, ov2]
  | .not a, env, s, hs, xs, h => by
    simp only [guardSeries] at h
    cases h1 : guardSeries D P env s a with
    | none => simp [h1] at h
    | some x =>
      simp only [h1, Option.map_some] at h
      have := Option.some.inj h
      subst this
      obtain ⟨o1, e1⟩ := guardSeries_eq hD P a env s hs x h1
      refine ⟨mapPieces_ok _ _ o1, ?_⟩
      simp only [TailCompiler.guardSeries, e1, Option.map_some]
      rw [mapPieces_ser (fun b : Bool => !b) (fun b : Bool => !b) id id (fun b => rfl) x]

theorem sumSeries_eq (hD : 0 < D) {α α' : Type} (ι : α → α') (f : α → Option (ISer Sc))
    (fP : α' → Option (TailCompiler.Series TailCompiler.Score)) {s : ISpan} (hs : s.Ok)
    (hf : ∀ a r, f a = some r →
      SerOk r ∧ fP (ι a) = some (ser (Sc.toScore D) r)) :
    ∀ (L : List α) r, sumSeries s f L = some r →
      SerOk r ∧ TailCompiler.sumSeries s.toSpan fP (L.map ι) = some (ser (Sc.toScore D) r)
  | [], r, h => by
    simp only [sumSeries] at h
    have := Option.some.inj h
    subst this
    refine ⟨onePiece_ok _ _ hs, ?_⟩
    simp only [TailCompiler.sumSeries, List.map_nil]
    rw [onePiece_ser, Sc.toScore_zero]
  | a :: as, r, h => by
    simp only [sumSeries] at h
    cases h1 : f a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : sumSeries s f as with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        obtain ⟨o1, e1⟩ := hf a x h1
        obtain ⟨o2, e2⟩ := sumSeries_eq hD ι f fP hs hf as y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (Sc.toScore D) (Sc.toScore D) x y o1 o2
        refine ⟨mapPieces_ok _ _ ov1, ?_⟩
        simp only [List.map_cons, TailCompiler.sumSeries, e1, e2, bind, Option.bind, pure]
        rw [mapPieces_ser (fun (p : Sc × Sc) => p.1.add p.2)
          (fun (p : TailCompiler.Score × TailCompiler.Score) => p.1.add p.2)
          (Prod.map (Sc.toScore D) (Sc.toScore D)) (Sc.toScore D)
          (fun p => Sc.toScore_add p.1 p.2) _, ov2]

theorem chooseExtreme_eq (hD : 0 < D) (P : ℕ) {s : ISpan} (hs : s.Ok) (m : Bool) (a b : Sc)
    {r : ISer Sc} (h : chooseExtreme P s m a b = some r) :
    SerOk r ∧ TailCompiler.chooseExtreme (P : ℚ) s.toSpan m (a.toScore D) (b.toScore D) =
      some (ser (Sc.toScore D) r) := by
  unfold chooseExtreme at h
  cases hd : ((a.sub b).signs (P : ℤ)).decisions s false with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.map_some] at h
    have := Option.some.inj h
    subst this
    obtain ⟨o, e⟩ := decisions_ser hD ((a.sub b).signs (P : ℤ)) hs false q hd
    refine ⟨mapPieces_ok _ _ o, ?_⟩
    unfold TailCompiler.chooseExtreme
    rw [← Sc.toScore_sub, ← Sc.signs_eq hD P, e]
    simp only [Option.map_some]
    rw [mapPieces_ser (fun first => if first == m then a else b)
      (fun first => if first == m then a.toScore D else b.toScore D) id (Sc.toScore D)
      (fun first => by by_cases h : (first == m) = true <;> simp [h]) q]

theorem residueSeries_eq (hD : 0 < D) (P : ℕ) (env : List IP) {s : ISpan} (hs : s.Ok)
    (a : ReciprocalAffine) {r : ISer Sc} (h : residueSeries D P env s a = some r) :
    SerOk r ∧ TailCompiler.residueSeries (P : ℚ) (env.map (IP.toPoly 1)) s.toSpan a =
      some (ser (Sc.toScore D) r) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold residueSeries at h
  cases hf : floorData D (P : ℤ) env a.toAffine with
  | none => simp [hf, bind, Option.bind] at h
  | some t =>
    obtain ⟨B, C, d⟩ := t
    simp only [hf, bind, Option.bind, pure] at h
    have := Option.some.inj h
    subst this
    obtain ⟨h1, h2⟩ := floorSeries_eq hD hs B C d
    refine ⟨mapPieces_ok _ _ h1, ?_⟩
    unfold TailCompiler.residueSeries
    simp only [floorData_eq hD P env a.toAffine hf, bind, Option.bind, pure]
    rw [mapPieces_ser _ (fun p : TailCompiler.Poly =>
        (⟨TailCompiler.Poly.const ((C : ℚ) / D),
          ⟨(B : ℚ) / D - p.c, -((P : ℚ) * ((C : ℚ) / D)), 0⟩⟩ : TailCompiler.Score))
      (IP.toPoly 1) (Sc.toScore D) ?_ _]
    · rw [h2]
    · intro p
      simp only [Sc.toScore, IP.toPoly_eq, TailCompiler.Poly.const]
      push_cast
      simp only [TailCompiler.Score.mk.injEq, TailCompiler.Poly.mk.injEq]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> first | rfl | (field_simp <;> try simp) | (field_simp; ring) | simp

theorem scaleSeries_eq (hD : 0 < D) (c : ℚ) :
    ∀ (xs : ISer Sc), SerOk xs → ∀ ys,
      TailCompiler.traverse (fun p => (p.val.scaleQ c).map fun v => (⟨p.span, v⟩ : IPc Sc)) xs =
        some ys →
      SerOk ys ∧ ser (Sc.toScore D) ys =
        TailCompiler.mapPieces (TailCompiler.Score.scale c) (ser (Sc.toScore D) xs)
  | [], _, ys, h => by
    simp only [TailCompiler.traverse] at h
    have := Option.some.inj h
    subst this
    exact ⟨fun p hp => by simp at hp, rfl⟩
  | p :: ps, hx, ys, h => by
    have hp : p.span.Ok := hx p List.mem_cons_self
    have hps : SerOk ps := fun q hq => hx q (List.mem_cons_of_mem _ hq)
    simp only [TailCompiler.traverse] at h
    cases hs : p.val.scaleQ c with
    | none => simp [hs, bind, Option.bind] at h
    | some v =>
      cases ht : TailCompiler.traverse
          (fun p => (p.val.scaleQ c).map fun v => (⟨p.span, v⟩ : IPc Sc)) ps with
      | none => simp [hs, ht, bind, Option.bind] at h
      | some zs =>
        simp only [hs, ht, bind, Option.bind, pure, Option.map_some] at h
        have := Option.some.inj h
        subst this
        obtain ⟨o, e⟩ := scaleSeries_eq hD c ps hps zs ht
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp
          · exact o q hq
        · simp only [ser, List.map_cons, TailCompiler.mapPieces] at e ⊢
          rw [e]
          simp only [List.cons.injEq, and_true]
          simp only [IPc.toPiece, Sc.scaleQ_eq hD hs]

theorem intScoreSeries_eq (hD : 0 < D) (P : ℕ) :
    ∀ (E : GExpr) (env : List IP) (s : ISpan), s.Ok → ∀ xs,
      intScoreSeries D P env s E = some xs →
      SerOk xs ∧ TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) s.toSpan E =
        some (ser (Sc.toScore D) xs)
  | .affine a b off, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : coeffPoly D env a with
    | none => simp [h1, bind, Option.bind] at h
    | some p =>
      cases h2 : coeffPoly D env b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some q =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        refine ⟨onePiece_ok _ _ hs, ?_⟩
        simp only [TailCompiler.scoreSeries, coeffPoly_eq hD env a h1, coeffPoly_eq hD env b h2,
          bind, Option.bind, pure]
        rfl
  | .integer a, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : integerSeries D P env s a with
    | none => simp [h1] at h
    | some x =>
      simp only [h1, Option.map_some] at h
      have := Option.some.inj h
      subst this
      obtain ⟨o1, e1⟩ := integerSeries_eq hD P a env s hs x h1
      refine ⟨mapPieces_ok _ _ o1, ?_⟩
      simp only [TailCompiler.scoreSeries, e1, Option.map_some]
      rw [mapPieces_ser _ (fun p : TailCompiler.Poly => (⟨p, TailCompiler.Poly.zero⟩ : TailCompiler.Score))
        (IP.toPoly 1) (Sc.toScore D) ?_ x]
      intro p
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      simp only [Sc.toScore, toPoly_zero, IP.toPoly_eq]
      push_cast
      simp only [TailCompiler.Score.mk.injEq, TailCompiler.Poly.mk.injEq, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · field_simp
      · field_simp
      · field_simp
      · simp [IP.zero, TailCompiler.Poly.zero]
  | .add a b, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : intScoreSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : intScoreSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        obtain ⟨o1, e1⟩ := intScoreSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := intScoreSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (Sc.toScore D) (Sc.toScore D) x y o1 o2
        refine ⟨mapPieces_ok _ _ ov1, ?_⟩
        simp only [TailCompiler.scoreSeries, e1, e2, bind, Option.bind, pure]
        rw [mapPieces_ser (fun (p : Sc × Sc) => p.1.add p.2)
          (fun (p : TailCompiler.Score × TailCompiler.Score) => p.1.add p.2)
          (Prod.map (Sc.toScore D) (Sc.toScore D)) (Sc.toScore D)
          (fun p => Sc.toScore_add p.1 p.2) _, ov2]
  | .scale c a, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : intScoreSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      simp only [h1, bind, Option.bind] at h
      obtain ⟨o1, e1⟩ := intScoreSeries_eq hD P a env s hs x h1
      obtain ⟨o2, e2⟩ := scaleSeries_eq hD c x o1 xs h
      refine ⟨o2, ?_⟩
      simp only [TailCompiler.scoreSeries, e1, Option.map_some]
      rw [e2]
  | .indexScale c a, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h0 : indexPoly env c with
    | none => simp [h0, bind, Option.bind] at h
    | some f =>
      cases h1 : intScoreSeries D P env s a with
      | none => simp [h0, h1, bind, Option.bind] at h
      | some x =>
        simp only [h0, h1, bind, Option.bind] at h
        obtain ⟨o1, e1⟩ := intScoreSeries_eq hD P a env s hs x h1
        obtain ⟨r1, r2⟩ := refinePieces_ser (Sc.toScore D) (Sc.toScore D)
          (fun w (z : Sc) => (Sc.indexScale f z).map (onePiece w))
          (fun w (z : TailCompiler.Score) =>
            (TailCompiler.Score.indexScale (f.toPoly 1) z).map (TailCompiler.onePiece w))
          (by
            intro w z r hw hr
            cases hm : Sc.indexScale f z with
            | none => simp [hm] at hr
            | some q =>
              simp only [hm, Option.map_some] at hr
              have := Option.some.inj hr
              subst this
              refine ⟨onePiece_ok _ _ hw, ?_⟩
              simp only [Sc.indexScale_eq hD hm, Option.map_some]
              rfl)
          x o1 xs h
        refine ⟨r1, ?_⟩
        simp only [TailCompiler.scoreSeries, indexPoly_eq env c f h0, e1, bind, Option.bind]
        exact r2
  | .choose g a b, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : guardSeries D P env s g with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      simp only [h1, bind, Option.bind] at h
      obtain ⟨o1, e1⟩ := guardSeries_eq hD P g env s hs x h1
      obtain ⟨r1, r2⟩ := refinePieces_ser id (Sc.toScore D)
        (fun w (t : Bool) => if t then intScoreSeries D P env w a else intScoreSeries D P env w b)
        (fun w (t : Bool) =>
          if t then TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w a
          else TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w b)
        (by
          intro w t r hw hr
          cases t
          · simp only [Bool.false_eq_true, ↓reduceIte, id] at hr ⊢
            exact intScoreSeries_eq hD P b env w hw r hr
          · simp only [↓reduceIte, id] at hr ⊢
            exact intScoreSeries_eq hD P a env w hw r hr)
        x o1 xs h
      refine ⟨r1, ?_⟩
      simp only [TailCompiler.scoreSeries, e1, bind, Option.bind]
      exact r2
  | .min a b, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : intScoreSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : intScoreSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind] at h
        obtain ⟨o1, e1⟩ := intScoreSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := intScoreSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (Sc.toScore D) (Sc.toScore D) x y o1 o2
        obtain ⟨r1, r2⟩ := refinePieces_ser (Prod.map (Sc.toScore D) (Sc.toScore D)) (Sc.toScore D)
          (fun w (p : Sc × Sc) => chooseExtreme P w false p.1 p.2)
          (fun w (p : TailCompiler.Score × TailCompiler.Score) =>
            TailCompiler.chooseExtreme (P : ℚ) w false p.1 p.2)
          (fun w p r hw hr => chooseExtreme_eq hD P hw false p.1 p.2 hr)
          _ ov1 xs h
        refine ⟨r1, ?_⟩
        simp only [TailCompiler.scoreSeries, e1, e2, bind, Option.bind]
        rw [← ov2]
        exact r2
  | .max a b, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : intScoreSeries D P env s a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : intScoreSeries D P env s b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind] at h
        obtain ⟨o1, e1⟩ := intScoreSeries_eq hD P a env s hs x h1
        obtain ⟨o2, e2⟩ := intScoreSeries_eq hD P b env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (Sc.toScore D) (Sc.toScore D) x y o1 o2
        obtain ⟨r1, r2⟩ := refinePieces_ser (Prod.map (Sc.toScore D) (Sc.toScore D)) (Sc.toScore D)
          (fun w (p : Sc × Sc) => chooseExtreme P w true p.1 p.2)
          (fun w (p : TailCompiler.Score × TailCompiler.Score) =>
            TailCompiler.chooseExtreme (P : ℚ) w true p.1 p.2)
          (fun w p r hw hr => chooseExtreme_eq hD P hw true p.1 p.2 hr)
          _ ov1 xs h
        refine ⟨r1, ?_⟩
        simp only [TailCompiler.scoreSeries, e1, e2, bind, Option.bind]
        rw [← ov2]
        exact r2
  | .sum lo hi body, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    cases h1 : integerSeries D P env s lo with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : integerSeries D P env s hi with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind] at h
        obtain ⟨o1, e1⟩ := integerSeries_eq hD P lo env s hs x h1
        obtain ⟨o2, e2⟩ := integerSeries_eq hD P hi env s hs y h2
        obtain ⟨ov1, ov2⟩ := overlay_ser (IP.toPoly 1) (IP.toPoly 1) x y o1 o2
        obtain ⟨r1, r2⟩ := refinePieces_ser (Prod.map (IP.toPoly 1) (IP.toPoly 1)) (Sc.toScore D)
          (fun w (p : IP × IP) => do
            let (l, d) ← p.1.readShift
            let (r, e) ← p.2.readShift
            if d ≠ e then none else
              sumSeries w (fun k : ℤ => intScoreSeries D P (⟨k, d, 0⟩ :: env) w body)
                (GExpr.indices l r))
          (fun w (p : TailCompiler.Poly × TailCompiler.Poly) => do
            let (l, d) ← p.1.readShift
            let (r, e) ← p.2.readShift
            if d ≠ e then none else
              TailCompiler.sumSeries w (fun k : ℤ => TailCompiler.scoreSeries (P : ℚ)
                (⟨(k : ℚ), (d : ℚ), 0⟩ :: env.map (IP.toPoly 1)) w body) (GExpr.indices l r))
          (by
            intro w p r hw hr
            cases h3 : p.1.readShift with
            | none => simp [h3, bind, Option.bind] at hr
            | some ld =>
              obtain ⟨l, d⟩ := ld
              cases h4 : p.2.readShift with
              | none => simp [h3, h4, bind, Option.bind] at hr
              | some re =>
                obtain ⟨r', e⟩ := re
                simp only [h3, h4, bind, Option.bind] at hr
                by_cases hde : d ≠ e
                · simp [hde] at hr
                · simp only [hde, ↓reduceIte] at hr
                  have key := sumSeries_eq hD (α := ℤ) (α' := ℤ) id
                    (fun k : ℤ => intScoreSeries D P (⟨k, d, 0⟩ :: env) w body)
                    (fun k : ℤ => TailCompiler.scoreSeries (P : ℚ)
                      (⟨(k : ℚ), (d : ℚ), 0⟩ :: env.map (IP.toPoly 1)) w.toSpan body) hw
                    (by
                      intro k r0 hr0
                      have := intScoreSeries_eq hD P body (⟨k, d, 0⟩ :: env) w hw r0 hr0
                      simp only [List.map_cons, toPoly_one_mk] at this
                      exact this)
                    (GExpr.indices l r') r hr
                  refine ⟨key.1, ?_⟩
                  have k2 := key.2
                  rw [List.map_id] at k2
                  simp only [Prod.map, IP.toPoly_one_readShift, h3, h4, bind, Option.bind, hde,
                    ↓reduceIte]
                  exact k2)
          _ ov1 xs h
        refine ⟨r1, ?_⟩
        simp only [TailCompiler.scoreSeries, e1, e2, bind, Option.bind]
        rw [← ov2]
        exact r2
  | .labels order body, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    have key := sumSeries_eq hD (α := ℤ) (α' := ℤ) id
      (fun k : ℤ => intScoreSeries D P (⟨k, 0, 0⟩ :: env) s body)
      (fun k : ℤ => TailCompiler.scoreSeries (P : ℚ)
        (TailCompiler.Poly.const (k : ℚ) :: env.map (IP.toPoly 1)) s.toSpan body) hs
      (by
        intro k r0 hr0
        have := intScoreSeries_eq hD P body (⟨k, 0, 0⟩ :: env) s hs r0 hr0
        simp only [List.map_cons, toPoly_one_mk, Int.cast_zero] at this
        exact this)
      order xs h
    refine ⟨key.1, ?_⟩
    simp only [TailCompiler.scoreSeries]
    have k2 := key.2
    rw [List.map_id] at k2
    exact k2
  | .residue a, env, s, hs, xs, h => by
    simp only [intScoreSeries] at h
    obtain ⟨o, e⟩ := residueSeries_eq hD P env hs a h
    refine ⟨o, ?_⟩
    simp only [TailCompiler.scoreSeries]
    exact e

end lemmas

/-! ### The drop-in tail emitter -/

/-- The plain rational of an integer point, by `Rat.divInt` (one `gcd`). -/
def ptQ (p : Pt) : ℚ := Rat.divInt p.num p.den

theorem ptQ_eq (p : Pt) : ptQ p = p.toRat := by
  simp [ptQ, Pt.toRat, Rat.divInt_eq_div]

/-- The plain series of an integer score series, converted once. -/
def serQ (D : ℕ) (xs : ISer Sc) : TailCompiler.Series TailCompiler.Score :=
  xs.map fun x => ⟨⟨ptQ x.span.lo, ptQ x.span.hi⟩, x.val.toScore D⟩

theorem serQ_eq (D : ℕ) (xs : ISer Sc) : serQ D xs = ser (Sc.toScore D) xs := by
  simp [serQ, ser, IPc.toPiece, ISpan.toSpan, ptQ_eq]

/-- The expression-driven tail on the integer compiler, at the caller's tail denominator `D`;
`GExpr.tailEmit` is the fallback when the integer compiler declines. -/
def tailEmitFastD (D : ℕ) (E : GExpr) (X : ℚ) : Option (ℚ × ℚ × List RootTailTerm) :=
  let P : ℚ := (Max.max 1 (TailCompiler.scorePeriod E) : ℕ)
  let U : ℚ := Max.max P (1 / X)
  match intScoreSeries D (Max.max 1 (TailCompiler.scorePeriod E)) []
      ⟨Pt.ofRat U, Pt.ofRat (U + P)⟩ E with
  | none => E.tailEmit X
  | some xs =>
    let ys := serQ D xs
    if TailCompiler.checkCover (U + P) U ys then
      (TailCompiler.traverse (TailCompiler.checkLeaf P) ys).map fun terms => (U, P, terms)
    else none

theorem tailEmitFastD_eq {D : ℕ} (hD : 0 < D) : tailEmitFastD D = GExpr.tailEmit := by
  funext E X
  unfold tailEmitFastD
  dsimp only
  split
  · rfl
  · rename_i xs hx
    have hsp : (⟨Pt.ofRat (Max.max (((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ)) (1 / X)),
        Pt.ofRat (Max.max (((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ)) (1 / X) +
          ((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ))⟩ : ISpan).Ok :=
      ⟨Pt.ofRat_ok _, Pt.ofRat_ok _⟩
    obtain ⟨_, e⟩ := intScoreSeries_eq hD _ E [] _ hsp xs hx
    simp only [ISpan.toSpan, Pt.ofRat_toRat, List.map_nil] at e
    unfold GExpr.tailEmit
    dsimp only
    rw [e, serQ_eq]
    simp only [bind, Option.bind]
    split
    · cases TailCompiler.traverse (TailCompiler.checkLeaf _) (ser (Sc.toScore D) xs) <;> rfl
    · rfl

#print axioms intScoreSeries_eq
#print axioms tailEmitFastD_eq

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
