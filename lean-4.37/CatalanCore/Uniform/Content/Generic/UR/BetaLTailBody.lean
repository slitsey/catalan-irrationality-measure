module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLTailTree3

/-! # Beta lookup tail, T1: the lookup series is the plain series

`tailSeriesL_rel`: whenever `tailSeriesL` returns a series, the plain compile of the padded B0 template
returns its plain image.  The pad, the seven floor binders, the above and window chooses and the pole
are the integer compiler's own code (`choose_rel`, `sum_rel`, `intScoreSeries_eq`); the tree branch is
`tree_rel`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR.IntEval (Pt)
open CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

theorem and_cov (P : ℚ) (env : List TailCompiler.Poly) (s : TailCompiler.Span) (hs : s.lower < s.upper)
    (a1 a2 : Affine) (s1 s2 : Bool) (CH : TailCompiler.Series Bool)
    (h : TailCompiler.guardSeries P env s (.and (.affine a1 s1) (.affine a2 s2)) = some CH) :
    TailCompiler.Cov s.lower s.upper CH := by
  have hdef : TailCompiler.guardSeries P env s (.and (.affine a1 s1) (.affine a2 s2)) =
      (do
        let xs ← TailCompiler.guardSeries P env s (.affine a1 s1)
        let ys ← TailCompiler.guardSeries P env s (.affine a2 s2)
        pure (TailCompiler.mapPieces (fun p : Bool × Bool => p.1 && p.2) (TailCompiler.overlay xs ys))) := rfl
  rw [hdef] at h
  cases h1 : TailCompiler.guardSeries P env s (.affine a1 s1) with
  | none => simp [h1] at h
  | some X =>
    cases h2 : TailCompiler.guardSeries P env s (.affine a2 s2) with
    | none => simp [h1, h2] at h
    | some Y =>
      simp only [h1, h2, bind, Option.bind, pure, Option.some.injEq] at h
      rw [← h]
      exact TailCompiler.cov_map _ (TailCompiler.overlay_spec X Y s.lower s.upper s.lower
        (table_cov _ _ _ _ s hs _ h1) (table_cov _ _ _ _ s hs _ h2) le_rfl).1


theorem guardNE_of_cov {D : ℕ} (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok) (g : Guard)
    (hc : ∀ Y, TailCompiler.guardSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan g = some Y →
      TailCompiler.Cov w.toSpan.lower w.toSpan.upper Y) :
    ∀ xs, guardSeries D P env w g = some xs → ∀ p ∈ xs, p.span.NE := by
  intro xs h p hp
  obtain ⟨o, e⟩ := guardSeries_eq hD P g env w hw xs h
  have cv := hc _ e
  exact TailCompiler.cov_lt cv (p.toPiece id) (List.mem_map_of_mem hp)

theorem floorNE {D : ℕ} (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok)
    (hlt : w.toSpan.lower < w.toSpan.upper) (a : Affine) :
    ∀ xs ys, integerSeries D P env w (.floor a) = some xs → integerSeries D P env w (.floor a) = some ys →
      ∀ p ∈ overlay xs ys, p.span.NE := by
  intro xs ys hx hy p hp
  obtain ⟨ox, ex⟩ := integerSeries_eq hD P (.floor a) env w hw xs hx
  obtain ⟨oy, ey⟩ := integerSeries_eq hD P (.floor a) env w hw ys hy
  obtain ⟨ov1, ov2⟩ := overlay_ser (IP.toPoly 1) (IP.toPoly 1) xs ys ox oy
  have hfl : ∀ zs, TailCompiler.integerSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan (.floor a) =
      some zs → ∀ q ∈ zs, q.span.lower < q.span.upper := by
    intro zs hz q hq
    unfold TailCompiler.integerSeries at hz
    cases hf : TailCompiler.floorData (P : ℚ) (env.map (IP.toPoly 1)) a with
    | none => simp [hf, bind, Option.bind] at hz
    | some t =>
      obtain ⟨b, c, d⟩ := t
      simp only [hf, bind, Option.bind, pure, Option.some.injEq] at hz
      subst hz
      exact TailCompiler.floorSeries_lt w.toSpan hlt b c d q hq
  have h1 := hfl _ ex
  have h2 := hfl _ ey
  have := TailCompiler.overlay_lt (ser (IP.toPoly 1) xs) (ser (IP.toPoly 1) ys) h1 h2
  rw [← ov2] at this
  exact this _ (List.mem_map_of_mem hp)

theorem add_rel {D : ℕ} (hD : 0 < D) (P : ℕ) (env : List IP) (w : ISpan) (hw : w.Ok) (a b : GExpr)
    (A B : Option (ISer Sc))
    (hA : RelS D A (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan a))
    (hB : RelS D B (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan b)) :
    RelS D (do
        let x ← A
        let y ← B
        pure (mapPieces (fun (z : Sc × Sc) => z.1.add z.2) (overlay x y)))
      (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan (.add a b)) := by
  intro xs h
  cases h1 : A with
  | none => simp [h1, bind, Option.bind] at h
  | some x =>
    cases h2 : B with
    | none => simp [h1, h2, bind, Option.bind] at h
    | some y =>
      simp only [h1, h2, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      obtain ⟨o1, e1⟩ := hA x h1
      obtain ⟨o2, e2⟩ := hB y h2
      obtain ⟨ov1, ov2⟩ := overlay_ser (Sc.toScore D) (Sc.toScore D) x y o1 o2
      refine ⟨mapPieces_ok _ _ ov1, ?_⟩
      simp only [TailCompiler.scoreSeries, e1, e2, bind, Option.bind, pure]
      rw [mapPieces_ser (fun (p : Sc × Sc) => p.1.add p.2)
        (fun (p : TailCompiler.Score × TailCompiler.Score) => p.1.add p.2)
        (Prod.map (Sc.toScore D) (Sc.toScore D)) (Sc.toScore D)
        (fun p => Sc.toScore_add p.1 p.2) _, ov2]

/-- The body of the B0 template (below the seven floor binders). -/
def bodyE (S : BetaScheme) : GExpr :=
  .choose (betaAboveGuard S) betaZeroE
    (.choose (betaWindowGuard S)
      (.add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ))
      (.scale (-1) (betaPoleExpr S)))

theorem body_rel {D : ℕ} (hD : 0 < D) (P : ℕ) (S : BetaScheme) (env : List IP) (w : ISpan)
    (hw : w.Ok) (hlt : w.NE) :
    RelS D (bodyLookupT betaAIface S D P env w)
      (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan (bodyE S)) := by
  unfold bodyLookupT bodyE
  apply choose_rel hD P env w hw
  · exact guardNE_of_cov hD P env w hw _ (fun Y h => table_cov _ _ _ _ w.toSpan hlt Y h)
  · intro w' hw' hlt' xs h
    exact intScoreSeries_eq hD P betaZeroE env w' hw' xs h
  · intro w' hw' hlt'
    apply choose_rel hD P env w' hw'
    · exact guardNE_of_cov hD P env w' hw' _ (fun Y h => and_cov _ _ w'.toSpan hlt' _ _ _ _ Y h)
    · intro w'' hw'' hlt''
      apply add_rel hD P env w'' hw''
      · intro xs h
        exact intScoreSeries_eq hD P _ env w'' hw'' xs h
      · exact tree_rel hD P S env w'' hw'' hlt''
    · intro w'' hw'' hlt'' xs h
      exact intScoreSeries_eq hD P _ env w'' hw'' xs h

/-- The padded template below `n` floor binders. -/
def bindE (S : BetaScheme) : ℕ → GExpr
  | 0 => bodyE S
  | n + 1 => .sum (.floor (betaForm S (Fin.ofNat 7 (6 - n))).toAffine)
      (.floor (betaForm S (Fin.ofNat 7 (6 - n))).toAffine) (bindE S n)

theorem bind_rel {D : ℕ} (hD : 0 < D) (P : ℕ) (S : BetaScheme) :
    ∀ (n : ℕ) (env : List IP) (w : ISpan), w.Ok → w.NE →
      RelS D (bindLookupT betaAIface S D P n env w)
        (TailCompiler.scoreSeries (P : ℚ) (env.map (IP.toPoly 1)) w.toSpan (bindE S n))
  | 0, env, w, hw, hlt => body_rel hD P S env w hw hlt
  | n + 1, env, w, hw, hlt => by
    show RelS D (sumSeriesLayer D P env w _ _ (bindLookupT betaAIface S D P n)) _
    exact sum_rel hD P env w hw _ _ (bindLookupT betaAIface S D P n) (bindE S n)
      (fun xs ys hx hy => floorNE hD P env w hw hlt _ xs ys hx hy)
      (fun env' w' hw' hlt' => bind_rel hD P S n env' w' hw' hlt')

theorem betaBind_eq (S : BetaScheme) : betaTemplateB0Of S = bindE S 7 := rfl

theorem tailSeriesL_rel {D : ℕ} (hD : 0 < D) (P : ℕ) (S : BetaScheme) (w : ISpan) (hw : w.Ok)
    (hlt : w.NE) :
    RelS D (tailSeriesL betaAIface S D P w)
      (TailCompiler.scoreSeries (P : ℚ) [] w.toSpan (betaTemplateB0PadOf S)) := by
  unfold tailSeriesL betaTemplateB0PadOf betaPad
  rw [betaBind_eq]
  have := choose_rel hD P [] w hw (betaPadGuard (betaPadN S))
    (bindLookupT betaAIface S D P 7 []) (bindLookupT betaAIface S D P 7 []) (bindE S 7) (bindE S 7)
    (guardNE_of_cov hD P [] w hw _ (fun Y h => by
      have := guardSeries_betaPad (betaPadN S) (Nat.succ_pos _) (P : ℚ) [] w.toSpan hlt
      simp only [List.map_nil] at h
      rw [this] at h
      cases h
      exact TailCompiler.cov_one hlt true))
    (fun w' hw' hlt' => bind_rel hD P S 7 [] w' hw' hlt')
    (fun w' hw' hlt' => bind_rel hD P S 7 [] w' hw' hlt')
  simpa using this

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
