module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTail

/-! # Integer tail, layers: the `.choose` and `.sum` cases with the branches abstracted

`RelS D A B`: whenever the integer series `A` is `some xs`, `xs` is well formed and the plain series `B`
is the plain image of `xs`.  `choose_rel` and `sum_rel` are the `.choose` / `.sum` cases of
`intScoreSeries_eq` with the branch evaluators abstracted and a nonempty-window premise on the
pieces handed to the branches.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

open CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

section layers

variable {α β α' β' : Type} {D : ℕ}

/-- `refinePieces` on integer series corresponds to the plain one. -/
theorem refinePieces_ser' (φ : α → α') (ψ : β → β')
    (f : ISpan → α → Option (ISer β))
    (fP : TailCompiler.Span → α' → Option (TailCompiler.Series β'))
    (hf : ∀ w a r, w.Ok → w.toSpan.lower < w.toSpan.upper → f w a = some r →
      SerOk r ∧ fP w.toSpan (φ a) = some (ser ψ r))
    (xs : ISer α) (hx : SerOk xs) (hxl : ∀ x ∈ xs, x.span.toSpan.lower < x.span.toSpan.upper) (ys : ISer β)
    (h : refinePieces f xs = some ys) :
    SerOk ys ∧ TailCompiler.refinePieces fP (ser φ xs) = some (ser ψ ys) := by
  unfold refinePieces at h
  cases ht : TailCompiler.traverse (fun x : IPc α => do
      let ys ← f x.span x.val
      if ys.all (fun y => x.span.contains y.span) then some ys else none) xs with
  | none => rw [ht] at h; simp at h
  | some zs =>
    rw [ht] at h
    simp only [Option.map_some] at h
    have hys : List.flatten zs = ys := Option.some.inj h
    subst hys
    -- each piece
    have step : ∀ x ∈ xs, ∀ r, (do
        let ys ← f x.span x.val
        if ys.all (fun y => x.span.contains y.span) then some ys else none) = some r →
        SerOk r ∧ (do
          let ys ← fP (x.toPiece φ).span (x.toPiece φ).value
          if ys.all (fun y => (x.toPiece φ).span.contains y.span) then some ys else none) =
          some (ser ψ r) := by
      intro x hxm r hr
      have hxo : x.span.Ok := hx x hxm
      cases hfx : f x.span x.val with
      | none => simp [hfx, bind, Option.bind] at hr
      | some r0 =>
        simp only [hfx, bind, Option.bind] at hr
        by_cases hall : r0.all (fun y => x.span.contains y.span) = true
        · simp only [hall] at hr
          have hr0 : r0 = r := Option.some.inj hr
          subst hr0
          obtain ⟨hro, hfp⟩ := hf x.span x.val r0 hxo (hxl x hxm) hfx
          refine ⟨hro, ?_⟩
          simp only [IPc.toPiece, hfp, bind, Option.bind]
          have : (ser ψ r0).all (fun y => x.span.toSpan.contains y.span) = true := by
            simp only [ser, List.all_map, List.all_eq_true, Function.comp, IPc.toPiece] at hall ⊢
            intro y hy
            exact (ISpan.contains_iff hxo (hro y hy)).mp (hall y hy)
          simp [this]
        · simp only [hall] at hr
          simp at hr
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨zl, hzl, hpz⟩ := List.mem_flatten.mp hp
      have hall := traverse_mem _ (fun r : ISer β => SerOk r ∧ True) xs zs
        (fun x hxm r hr => ⟨(step x hxm r hr).1, trivial⟩) ht zl hzl
      exact hall.1 p hpz
    · unfold TailCompiler.refinePieces
      have key := traverse_ser _ (fun p : TailCompiler.Piece α' => (do
          let ys ← fP p.span p.value
          if ys.all (fun y => p.span.contains y.span) then some ys else none))
        (fun x : IPc α => x.toPiece φ) (ser ψ) xs zs
        (fun x hxm r hr => (step x hxm r hr).2) ht
      simp only [ser, List.map_flatten] at key ⊢
      rw [key]
      simp only [Option.map]
      rfl


/-- `intScoreSeries`'s `.choose` case with the branches abstracted. -/
def chooseSeriesLayer (D P : ℕ) (env : List IP) (w : ISpan) (g : Guard)
    (fa fb : ISpan → Option (ISer Sc)) : Option (ISer Sc) := do
  let xs ← guardSeries D P env w g
  refinePieces (fun w' takeYes => if takeYes then fa w' else fb w') xs

/-- `intScoreSeries`'s `.sum` case with the body abstracted. -/
def sumSeriesLayer (D P : ℕ) (env : List IP) (w : ISpan) (lo hi : IExpr)
    (body : List IP → ISpan → Option (ISer Sc)) : Option (ISer Sc) := do
  let xs ← integerSeries D P env w lo
  let ys ← integerSeries D P env w hi
  refinePieces (fun w' (ab : IP × IP) => do
    let (l, d) ← ab.1.readShift
    let (r, e) ← ab.2.readShift
    if d ≠ e then none else
      sumSeries w' (fun k : ℤ => body (⟨k, d, 0⟩ :: env) w') (GExpr.indices l r))
    (overlay xs ys)

/-- Several series over one window, combined into one series of lists (one overlay each). -/
def combineSer {α : Type} (w : ISpan) (ss : List (ISer α)) : ISer (List α) :=
  ss.foldl (fun comb s => mapPieces (fun p => p.1 ++ [p.2]) (overlay comb s)) (onePiece w [])

def RelS (D : ℕ) (A : Option (ISer Sc)) (B : Option (TailCompiler.Series TailCompiler.Score)) : Prop :=
  ∀ xs, A = some xs → SerOk xs ∧ B = some (ser (Sc.toScore D) xs)

/-- The nonempty-window predicate on an integer span. -/
def ISpan.NE (w : ISpan) : Prop := w.toSpan.lower < w.toSpan.upper


theorem choose_rel (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok) (g : Guard)
    (fa fb : ISpan → Option (ISer Sc)) (a b : GExpr)
    (hg : ∀ xs, guardSeries D P env w g = some xs → ∀ p ∈ xs, p.span.NE)
    (ha : ∀ w', w'.Ok → w'.NE →
      RelS D (fa w') (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w'.toSpan a))
    (hb : ∀ w', w'.Ok → w'.NE →
      RelS D (fb w') (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w'.toSpan b)) :
    RelS D (chooseSeriesLayer D P env w g fa fb)
      (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan (.choose g a b)) := by
  intro xs h
  unfold chooseSeriesLayer at h
  cases h1 : guardSeries D P env w g with
  | none => simp [h1, bind, Option.bind] at h
  | some x =>
    simp only [h1, bind, Option.bind] at h
    obtain ⟨o1, e1⟩ := guardSeries_eq hD P g env w hw x h1
    obtain ⟨r1, r2⟩ := refinePieces_ser' id (Sc.toScore D)
      (fun w' takeYes => if takeYes then fa w' else fb w')
      (fun w' (t : Bool) =>
        if t then TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w' a
        else TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w' b)
      (by
        intro w' t r hw' hlt hr
        cases t
        · simp only [Bool.false_eq_true, ↓reduceIte, id] at hr ⊢
          exact hb w' hw' hlt r hr
        · simp only [↓reduceIte, id] at hr ⊢
          exact ha w' hw' hlt r hr)
      x o1 (hg x h1) xs h
    refine ⟨r1, ?_⟩
    simp only [TailCompiler.scoreSeries, e1, bind, Option.bind]
    exact r2

theorem sum_rel (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok) (lo hi : IExpr)
    (body : List IP → ISpan → Option (ISer Sc)) (E : GExpr)
    (hl : ∀ xs ys, integerSeries D P env w lo = some xs → integerSeries D P env w hi = some ys →
      ∀ p ∈ overlay xs ys, p.span.NE)
    (hbody : ∀ env' w', w'.Ok → w'.NE →
      RelS D (body env' w') (TailCompiler.scoreSeries (P : ℚ) (env'.map (IP.toPoly 1)) w'.toSpan E)) :
    RelS D (sumSeriesLayer D P env w lo hi body)
      (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan (.sum lo hi E)) := by
  intro xs h
  unfold sumSeriesLayer at h
  cases h1 : integerSeries D P env w lo with
  | none => simp [h1, bind, Option.bind] at h
  | some x =>
    cases h2 : integerSeries D P env w hi with
    | none => simp [h1, h2, bind, Option.bind] at h
    | some y =>
      simp only [h1, h2, bind, Option.bind] at h
      obtain ⟨o1, e1⟩ := integerSeries_eq hD P lo env w hw x h1
      obtain ⟨o2, e2⟩ := integerSeries_eq hD P hi env w hw y h2
      obtain ⟨ov1, ov2⟩ := overlay_ser (IP.toPoly 1) (IP.toPoly 1) x y o1 o2
      obtain ⟨r1, r2⟩ := refinePieces_ser' (Prod.map (IP.toPoly 1) (IP.toPoly 1)) (Sc.toScore D)
        (fun w' (p : IP × IP) => do
          let (l, d) ← p.1.readShift
          let (r, e) ← p.2.readShift
          if d ≠ e then none else
            sumSeries w' (fun k : ℤ => body (⟨k, d, 0⟩ :: env) w') (GExpr.indices l r))
        (fun w' (p : TailCompiler.Poly × TailCompiler.Poly) => do
          let (l, d) ← p.1.readShift
          let (r, e) ← p.2.readShift
          if d ≠ e then none else
            TailCompiler.sumSeries w' (fun k : ℤ => TailCompiler.scoreSeries (P : ℚ)
              (⟨(k : ℚ), (d : ℚ), 0⟩ :: env.map (IP.toPoly 1)) w' E) (GExpr.indices l r))
        (by
          intro w' p r hw' hlt hr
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
                  (fun k : ℤ => body (⟨k, d, 0⟩ :: env) w')
                  (fun k : ℤ => TailCompiler.scoreSeries (P : ℚ)
                    (⟨(k : ℚ), (d : ℚ), 0⟩ :: env.map (IP.toPoly 1)) w'.toSpan E) hw'
                  (by
                    intro k r0 hr0
                    have := hbody (⟨k, d, 0⟩ :: env) w' hw' hlt r0 hr0
                    simp only [List.map_cons, toPoly_one_mk] at this
                    exact this)
                  (GExpr.indices l r') r hr
                refine ⟨key.1, ?_⟩
                have k2 := key.2
                rw [List.map_id] at k2
                simp only [Prod.map, IP.toPoly_one_readShift, h3, h4, bind, Option.bind, hde,
                  ↓reduceIte]
                exact k2)
        _ ov1 (hl x y h1 h2) xs h
      refine ⟨r1, ?_⟩
      simp only [TailCompiler.scoreSeries, e1, e2, bind, Option.bind]
      rw [← ov2]
      exact r2

end layers

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
