module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote4

/-! # Tail series denotation, D5: single-piece expressions

Scores of expressions whose pieces are all the one window: `add`, `scale`, `affine`, `max` of
single-piece series are single pieces (`max` is the nested envelope).  Coordinates of a score
(`Score.cd`) make score identities coordinate-wise rational identities.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.TailCompiler

open CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

def Score.cd : Fin 6 → Score → ℚ
  | 0, x => x.a.c
  | 1, x => x.a.l
  | 2, x => x.a.q
  | 3, x => x.b.c
  | 4, x => x.b.l
  | 5, x => x.b.q

theorem Score.ext_cd {x y : Score} (h : ∀ i, x.cd i = y.cd i) : x = y := by
  rcases x with ⟨⟨a, b, c⟩, ⟨d, e, f⟩⟩
  rcases y with ⟨⟨a', b', c'⟩, ⟨d', e', f'⟩⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [Score.cd] at h0 h1 h2 h3 h4 h5
  simp [h0, h1, h2, h3, h4, h5]

@[simp] theorem Score.cd_add (i : Fin 6) (x y : Score) : (x.add y).cd i = x.cd i + y.cd i := by
  fin_cases i <;> simp [Score.add, Poly.add, Score.cd]

@[simp] theorem Score.cd_scale (i : Fin 6) (c : ℚ) (x : Score) : (x.scale c).cd i = c * x.cd i := by
  fin_cases i <;> simp [Score.scale, Poly.scale, Score.cd]

@[simp] theorem Score.cd_zero (i : Fin 6) : Score.zero.cd i = 0 := by
  fin_cases i <;> simp [Score.zero, Poly.zero, Score.cd]

theorem overlay_one {α β : Type} (s : Span) (hs : s.lower < s.upper) (a : α) (b : β) :
    overlay (onePiece s a) (onePiece s b) = onePiece s (a, b) := by
  rcases s with ⟨l, u⟩
  simp only at hs
  simp [overlay, overlayRow, onePiece, not_le.mpr hs, max_self, min_self]

theorem score_add_one (P : ℚ) (env : List Poly) (s : Span) (hs : s.lower < s.upper) (a b : GExpr)
    (x y : Score) (ha : scoreSeries P env s a = some (onePiece s x))
    (hb : scoreSeries P env s b = some (onePiece s y)) :
    scoreSeries P env s (.add a b) = some (onePiece s (x.add y)) := by
  simp only [scoreSeries, ha, hb, bind, Option.bind, pure, overlay_one s hs]
  simp [mapPieces, onePiece]

theorem score_scale_one (P : ℚ) (env : List Poly) (s : Span) (a : GExpr) (c : ℚ)
    (x : Score) (ha : scoreSeries P env s a = some (onePiece s x)) :
    scoreSeries P env s (.scale c a) = some (onePiece s (x.scale c)) := by
  simp [scoreSeries, ha, mapPieces, onePiece]

theorem score_affine_one (P : ℚ) (env : List Poly) (s : Span) (a b : Coeff) (off : Coeff) (pa pb : Poly)
    (ha : coeffPoly env a = some pa) (hb : coeffPoly env b = some pb) :
    scoreSeries P env s (.affine a b off) = some (onePiece s ⟨pa, pb⟩) := by
  simp [scoreSeries, ha, hb, bind, Option.bind, pure]


/-- The envelope of single-piece atoms (plain): the `.max` fold, innermost the zero score. -/
def envelopeP (P : ℚ) (sp : Span) : List Score → Option (Series Score)
  | [] => some (onePiece sp Score.zero)
  | a :: as => do
    let ys ← envelopeP P sp as
    refinePieces (fun w2 (p : Score × Score) => chooseExtreme P w2 true p.1 p.2)
      (overlay (onePiece sp a) ys)

theorem score_max_fold (P : ℚ) (env : List Poly) (s : Span) (z : GExpr)
    (hz : scoreSeries P env s z = some (onePiece s Score.zero)) :
    ∀ (As : List GExpr) (vs : List Score),
      List.Forall₂ (fun e v => scoreSeries P env s e = some (onePiece s v)) As vs →
      scoreSeries P env s (As.foldr (fun e acc => .max e acc) z) = envelopeP P s vs
  | [], [], _ => by simpa [envelopeP] using hz
  | e :: As, v :: vs, h => by
    cases h with
    | cons h1 h2 =>
      have ih := score_max_fold P env s z hz As vs h2
      simp only [List.foldr_cons, scoreSeries, h1, ih, envelopeP, bind, Option.bind]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem traverse_ex {A B : Type} (g : A → Option B) :
    ∀ (xs : List A) (zs : List B), traverse g xs = some zs → ∀ x ∈ xs, ∃ z, g x = some z
  | [], zs, _, x, hx => by simp at hx
  | a :: as, zs, h, x, hx => by
    simp only [traverse] at h
    cases hb : g a with
    | none => simp [hb, bind, Option.bind] at h
    | some b =>
      cases hbs : traverse g as with
      | none => simp [hb, hbs, bind, Option.bind] at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, hb⟩
        · exact traverse_ex g as bs hbs x hx

theorem refine_inv {α β : Type} (f : Span → α → Option (Series β)) (xs : Series α) (ys : Series β)
    (h : refinePieces f xs = some ys) : ∀ x ∈ xs, ∃ r, f x.span x.value = some r := by
  unfold refinePieces at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨zs, hz, _⟩ := h
  intro x hx
  obtain ⟨z, hzx⟩ := traverse_ex _ xs zs hz x hx
  cases hf : f x.span x.value with
  | none => simp [hf, bind, Option.bind] at hzx
  | some r => exact ⟨r, rfl⟩

theorem chooseExtreme_cov (P : ℚ) (s : Span) (m : Bool) (a b : Score) (hs : s.lower < s.upper)
    (r : Series Score) (h : chooseExtreme P s m a b = some r) : Cov s.lower s.upper r := by
  unfold chooseExtreme at h
  cases hd : ((a.sub b).signs P).decisions s false with
  | none => simp [hd] at h
  | some q =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact cov_map _ (decisions_spec _ s false hs q hd).1

theorem envelopeP_cov (P : ℚ) (sp : Span) (hs : sp.lower < sp.upper) :
    ∀ (as : List Score) (ys : Series Score), envelopeP P sp as = some ys → Cov sp.lower sp.upper ys
  | [], ys, h => by
    simp only [envelopeP, Option.some.injEq] at h
    rw [← h]; exact cov_one hs _
  | a :: as, ys, h => by
    unfold envelopeP at h
    cases h1 : envelopeP P sp as with
    | none => simp [h1, bind, Option.bind] at h
    | some ys' =>
      simp only [h1, bind, Option.bind] at h
      have c1 := envelopeP_cov P sp hs as ys' h1
      obtain ⟨o1, o2⟩ := overlay_spec (onePiece sp a) ys' sp.lower sp.upper sp.lower
        (cov_one hs a) c1 le_rfl
      have hex := refine_inv _ _ ys h
      obtain ⟨ys2, hys2, hc, _⟩ := refine_spec
        (fun w2 (p : Score × Score) => chooseExtreme P w2 true p.1 p.2) _ sp.lower sp.upper o1
        (fun x hx => by
          obtain ⟨r, hr⟩ := hex x hx
          exact ⟨r, hr, chooseExtreme_cov P _ true _ _ (cov_lt o1 x hx) r hr⟩)
      rw [hys2] at h
      cases h
      exact hc


/-! ### nonempty pieces -/

theorem overlayRow_lt {α β : Type} (x : Piece α) (hx : x.span.lower < x.span.upper) :
    ∀ (ys : Series β), (∀ y ∈ ys, y.span.lower < y.span.upper) →
      (∀ z ∈ (overlayRow x ys).1, z.span.lower < z.span.upper) ∧
      (∀ r ∈ (overlayRow x ys).2, r ∈ ys)
  | [], _ => by simp [overlayRow]
  | y :: ys, hy => by
    have hy0 := hy y List.mem_cons_self
    have hys : ∀ z ∈ ys, z.span.lower < z.span.upper := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    unfold overlayRow
    by_cases hA : y.span.upper ≤ x.span.lower
    · rw [if_pos hA]
      obtain ⟨i1, i2⟩ := overlayRow_lt x hx ys hys
      exact ⟨i1, fun r hr => List.mem_cons_of_mem _ (i2 r hr)⟩
    · rw [if_neg hA]
      by_cases hB : x.span.upper ≤ y.span.lower
      · rw [if_pos hB]
        exact ⟨by simp, fun r hr => hr⟩
      · rw [if_neg hB]
        have hz : max x.span.lower y.span.lower < min x.span.upper y.span.upper :=
          max_lt (lt_min hx (not_le.mp hB |> fun h => by linarith)) (lt_min (not_le.mp hA |> fun h => by linarith) hy0)
        by_cases hC : x.span.upper < y.span.upper
        · rw [if_pos hC]
          exact ⟨by simpa using hz, fun r hr => hr⟩
        · rw [if_neg hC]
          by_cases hD : x.span.upper = y.span.upper
          · rw [if_pos hD]
            exact ⟨by simpa using hz, fun r hr => List.mem_cons_of_mem _ hr⟩
          · rw [if_neg hD]
            obtain ⟨i1, i2⟩ := overlayRow_lt x hx ys hys
            refine ⟨?_, fun r hr => List.mem_cons_of_mem _ (i2 r hr)⟩
            intro z hz'
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact hz
            · exact i1 z hz'

theorem overlay_lt {α β : Type} : ∀ (xs : Series α) (ys : Series β),
    (∀ x ∈ xs, x.span.lower < x.span.upper) → (∀ y ∈ ys, y.span.lower < y.span.upper) →
      ∀ z ∈ overlay xs ys, z.span.lower < z.span.upper
  | [], _, _, _ => by simp [overlay]
  | x :: xs, ys, hx, hy => by
    obtain ⟨i1, i2⟩ := overlayRow_lt x (hx x List.mem_cons_self) ys hy
    intro z hz
    simp only [overlay, List.mem_append] at hz
    rcases hz with hz | hz
    · exact i1 z hz
    · exact overlay_lt xs _ (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (i2 a ha)) z hz

end CatalanCore.Uniform.Content.Generic.UR.TailCompiler
