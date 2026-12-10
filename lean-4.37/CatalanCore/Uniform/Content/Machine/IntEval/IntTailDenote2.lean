module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote

/-! # Tail series denotation, D2: overlay, refinement, maps

Tiling and point-evaluation rules of `onePiece`, `mapPieces`, `overlay`, `refinePieces`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.TailCompiler

variable {α β γ : Type}

theorem sat_append (xs ys : Series α) (t : ℚ) : sat (xs ++ ys) t = (sat xs t).or (sat ys t) := by
  induction xs with
  | nil => simp [sat_nil]
  | cons p ps ih =>
    rw [List.cons_append, sat_cons, sat_cons, ih]
    by_cases h : p.span.lower < t ∧ t < p.span.upper <;> simp [h]

theorem cov_append {a b c : ℚ} : ∀ {xs ys : Series α}, Cov a b xs → Cov b c ys → Cov a c (xs ++ ys)
  | [], ys, h1, h2 => by
    have h1' : a = b := h1
    subst h1'; simpa using h2
  | p :: ps, ys, h1, h2 => ⟨h1.1, h1.2.1, cov_append h1.2.2 h2⟩

theorem cov_mem {a b : ℚ} : ∀ {xs : Series α}, Cov a b xs → ∀ y ∈ xs, a ≤ y.span.lower ∧ y.span.upper ≤ b
  | [], _, y, hy => by simp at hy
  | p :: ps, h, y, hy => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h1.ge, h3.le⟩
    · have := cov_mem h3 y hy
      exact ⟨by linarith [this.1], this.2⟩

theorem cov_one {lo hi : ℚ} (h : lo < hi) (a : α) : Cov lo hi (onePiece ⟨lo, hi⟩ a) :=
  ⟨rfl, h, rfl⟩

theorem sat_one {lo hi : ℚ} (a : α) (t : ℚ) :
    sat (onePiece ⟨lo, hi⟩ a) t = if lo < t ∧ t < hi then some a else none := by
  simp [onePiece, sat_cons, sat_nil]

theorem cov_map (f : α → β) : ∀ {lo hi : ℚ} {xs : Series α}, Cov lo hi xs → Cov lo hi (mapPieces f xs)
  | lo, hi, [], h => h
  | lo, hi, p :: ps, h => ⟨h.1, h.2.1, cov_map f h.2.2⟩

theorem sat_map (f : α → β) (xs : Series α) (t : ℚ) : sat (mapPieces f xs) t = (sat xs t).map f := by
  induction xs with
  | nil => simp [mapPieces, sat_nil]
  | cons p ps ih =>
    simp only [mapPieces, List.map_cons] at ih ⊢
    rw [sat_cons, sat_cons, ih]
    by_cases h : p.span.lower < t ∧ t < p.span.upper <;> simp [h]

/-! ### overlay -/

def OvInv (x : Piece α) (c l0 hi : ℚ) (ys : Series β) : Prop :=
  x.span.lower ≤ c ∧ c < x.span.upper ∧ x.span.upper ≤ hi ∧ l0 ≤ c ∧ max x.span.lower l0 = c ∧
    Cov l0 hi ys

theorem overlayRow_spec (x : Piece α) : ∀ (ys : Series β) (c l0 hi : ℚ), OvInv x c l0 hi ys →
    Cov c x.span.upper (overlayRow x ys).1 ∧ (∃ l1, l1 ≤ x.span.upper ∧ Cov l1 hi (overlayRow x ys).2) ∧
    (∀ t, c < t → t < x.span.upper → sat (overlayRow x ys).1 t = (sat ys t).map (fun b => (x.value, b))) ∧
    (∀ t, x.span.upper < t → sat (overlayRow x ys).2 t = sat ys t)
  | [], c, l0, hi, ⟨h1, h2, h3, h4, h5, h6⟩ => by
    have : l0 = hi := h6
    exfalso; linarith
  | y :: ys, c, l0, hi, ⟨h1, h2, h3, h4, h5, h6⟩ => by
    obtain ⟨hy1, hy2, hy3⟩ := h6
    unfold overlayRow
    by_cases hA : y.span.upper ≤ x.span.lower
    · rw [if_pos hA]
      have hc : c = x.span.lower := by
        rw [← h5]; rw [max_eq_left]; linarith
      have := overlayRow_spec x ys c y.span.upper hi
        ⟨h1, h2, h3, by linarith, by rw [← hc] at hA ⊢; exact max_eq_left hA, hy3⟩
      obtain ⟨i1, i2, i3, i4⟩ := this
      refine ⟨i1, i2, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
      · rw [i3 t ht1 ht2, sat_cons, if_neg (by intro hh; linarith [hh.2])]
      · rw [i4 t ht, sat_cons, if_neg (by intro hh; linarith [hh.2])]
    · rw [if_neg hA]
      by_cases hB : x.span.upper ≤ y.span.lower
      · exfalso; linarith
      · rw [if_neg hB]
        have hz : max x.span.lower y.span.lower = c := by rw [← h5, hy1]
        simp only
        by_cases hC : x.span.upper < y.span.upper
        · rw [if_pos hC]
          have hm : min x.span.upper y.span.upper = x.span.upper := min_eq_left hC.le
          refine ⟨?_, ⟨l0, by linarith, ⟨hy1, hy2, hy3⟩⟩, fun t ht1 ht2 => ?_, fun t ht => rfl⟩
          · simp [Cov, hz, hm, h2]
          · simp only [sat_cons, sat_nil, hz, hm]
            rw [if_pos ⟨ht1, ht2⟩, if_pos ⟨by linarith, by linarith⟩]
            simp
        · rw [if_neg hC]
          by_cases hD : x.span.upper = y.span.upper
          · rw [if_pos hD]
            have hm : min x.span.upper y.span.upper = x.span.upper := min_eq_left hD.le
            refine ⟨?_, ⟨y.span.upper, by linarith, hy3⟩, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
            · simp [Cov, hz, hm, h2]
            · simp only [sat_cons, sat_nil, hz, hm]
              rw [if_pos ⟨ht1, ht2⟩, if_pos ⟨by linarith, by linarith⟩]
              simp
            · rw [sat_cons, if_neg (by intro hh; linarith [hh.2])]
          · rw [if_neg hD]
            have hgt : y.span.upper < x.span.upper := by
              rcases lt_or_gt_of_ne hD with h | h
              · exact absurd h hC
              · exact h
            have hm : min x.span.upper y.span.upper = y.span.upper := min_eq_right hgt.le
            have hxl : x.span.lower < y.span.upper := lt_of_not_ge hA
            have := overlayRow_spec x ys y.span.upper y.span.upper hi
              ⟨hxl.le, hgt, h3, le_rfl, max_eq_right hxl.le, hy3⟩
            obtain ⟨i1, i2, i3, i4⟩ := this
            have hcl : c < y.span.upper := by rw [← h5]; exact max_lt hxl hy2
            refine ⟨?_, i2, fun t ht1 ht2 => ?_, fun t ht => ?_⟩
            · simp only [Cov, hz, hm]; exact ⟨trivial, hcl, i1⟩
            · simp only [sat_cons, hz, hm]
              by_cases ht : t < y.span.upper
              · rw [if_pos ⟨ht1, ht⟩, if_pos ⟨by linarith, ht⟩]
                simp
              · rw [if_neg (by intro hh; linarith [hh.2]),
                  if_neg (by intro hh; linarith [hh.2])]
                rcases eq_or_lt_of_le (not_lt.mp ht) with he | hlt
                · rw [← he]
                  rw [Cov.sat_le i1 _ le_rfl, Cov.sat_le hy3 _ le_rfl]; rfl
                · exact i3 t hlt ht2
            · rw [i4 t ht, sat_cons, if_neg (by intro hh; linarith [hh.2])]

theorem overlay_spec : ∀ (xs : Series α) (ys : Series β) (lo hi l0 : ℚ), Cov lo hi xs → Cov l0 hi ys →
    l0 ≤ lo → Cov lo hi (overlay xs ys) ∧ ∀ t, lo < t → t < hi →
      sat (overlay xs ys) t = (match sat xs t, sat ys t with
        | some a, some b => some (a, b)
        | _, _ => none)
  | [], ys, lo, hi, l0, hx, hy, hl => by
    have : lo = hi := hx
    subst this
    exact ⟨hx, fun t h1 h2 => by linarith⟩
  | x :: xs, ys, lo, hi, l0, hx, hy, hl => by
    obtain ⟨hx1, hx2, hx3⟩ := hx
    have hle := hx3.le
    obtain ⟨r1, ⟨l1, hl1, r2⟩, r3, r4⟩ := overlayRow_spec x ys lo l0 hi
      ⟨hx1.le, hx2, hle, hl, by rw [hx1]; exact max_eq_left hl, hy⟩
    have hx1' : x.span.lower = lo := hx1
    obtain ⟨o1, o2⟩ := overlay_spec xs (overlayRow x ys).2 x.span.upper hi l1 hx3 r2 hl1
    have heq : overlay (x :: xs) ys = (overlayRow x ys).1 ++ overlay xs (overlayRow x ys).2 := by
      simp only [overlay]
    rw [heq]
    refine ⟨cov_append r1 o1, fun t ht1 ht2 => ?_⟩
    rw [sat_append, sat_cons]
    by_cases ha : t < x.span.upper
    · rw [Cov.sat_le o1 t ha.le, r3 t ht1 ha, if_pos ⟨by rw [hx1']; exact ht1, ha⟩]
      cases sat ys t <;> simp
    · rw [Cov.sat_ge r1 t (not_lt.mp ha)]
      rw [if_neg (by intro hh; exact ha hh.2)]
      rcases eq_or_lt_of_le (not_lt.mp ha) with he | hlt
      · rw [← he, Cov.sat_le o1 _ le_rfl, Cov.sat_le hx3 _ le_rfl]; simp
      · rw [o2 t hlt ht2, r4 t hlt, Option.none_or]

/-! ### refinement -/

theorem refine_cons_some (f : Span → α → Option (Series β)) (x : Piece α) (xs : Series α)
    (r ys : Series β) (hr : f x.span x.value = some r)
    (hall : r.all (fun y => x.span.contains y.span) = true)
    (hys : refinePieces f xs = some ys) : refinePieces f (x :: xs) = some (r ++ ys) := by
  unfold refinePieces at hys ⊢
  rw [Option.map_eq_some_iff] at hys
  obtain ⟨zs, hz, rfl⟩ := hys
  rw [traverse, hz]
  simp only [hr, hall, bind, Option.bind, if_true, pure]
  simp [List.flatten_cons]

theorem refine_spec (f : Span → α → Option (Series β)) :
    ∀ (xs : Series α) (lo hi : ℚ), Cov lo hi xs →
    (∀ x ∈ xs, ∃ r, f x.span x.value = some r ∧ Cov x.span.lower x.span.upper r) →
    ∃ ys, refinePieces f xs = some ys ∧ Cov lo hi ys ∧
      (∀ x ∈ xs, ∀ r, f x.span x.value = some r → ∀ t, x.span.lower < t → t < x.span.upper →
        sat ys t = sat r t) ∧
      (∀ t, lo < t → t < hi → sat xs t = none → sat ys t = none)
  | [], lo, hi, hx, hf => by
    have : lo = hi := hx
    refine ⟨[], by simp [refinePieces, traverse], hx, by simp, fun t h1 h2 _ => by linarith⟩
  | x :: xs, lo, hi, hx, hf => by
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨r, hr, hcr⟩ := hf x List.mem_cons_self
    obtain ⟨ys, hys, c1, c2, c3⟩ := refine_spec f xs x.span.upper hi hx3
      (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have hall : r.all (fun y => x.span.contains y.span) = true := by
      simp only [List.all_eq_true]
      intro y hy
      have := cov_mem hcr y hy
      simp [Span.contains, this.1, this.2]
    refine ⟨r ++ ys, ?_, ?_, ?_, ?_⟩
    · exact refine_cons_some f x xs r ys hr hall hys
    · have := cov_append hcr c1
      rw [hx1] at this
      exact this
    · intro z hz r' hr' t ht1 ht2
      rw [sat_append]
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hr] at hr'
        have := Option.some.inj hr'
        subst this
        rw [Cov.sat_le c1 t ht2.le, Option.or_none]
      · have hzl := (cov_mem hx3 z hz).1
        rw [Cov.sat_ge hcr t (by linarith), Option.none_or]
        exact c2 z hz r' hr' t ht1 ht2
    · intro t ht1 ht2 hn
      rw [sat_cons] at hn
      by_cases hin : x.span.lower < t ∧ t < x.span.upper
      · rw [if_pos hin] at hn; simp at hn
      · rw [if_neg hin] at hn
        have hge : x.span.upper ≤ t := by
          by_contra hh
          exact hin ⟨by linarith, not_le.mp hh⟩
        rw [sat_append, Cov.sat_ge hcr t hge, Option.none_or]
        rcases eq_or_lt_of_le hge with he | hlt
        · rw [← he]; exact Cov.sat_le c1 _ le_rfl
        · exact c3 t hlt ht2 hn

end CatalanCore.Uniform.Content.Generic.UR.TailCompiler
