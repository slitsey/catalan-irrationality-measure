module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote3

/-! # Tail series denotation, D4: floors over sub-windows

A floor series that is one piece spanning its window stays one piece on every sub-window
(`floorSeries_single`), hence so does a residue series (`residueSeries_single`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.TailCompiler

open CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

theorem cell_iff (a b : ℚ) (hb : b ≠ 0) (k : ℤ) (t : ℚ) :
    (min (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b) ≤ t ∧
      t ≤ max (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b)) ↔
    ((k : ℚ) ≤ a + b * t ∧ a + b * t ≤ (k : ℚ) + 1) := by
  have e : ((k : ℚ) + 1 - a) / b = ((k : ℚ) - a) / b + 1 / b := by field_simp; ring
  rcases lt_or_gt_of_ne hb with hn | hp
  · have h1 : ((k : ℚ) + 1 - a) / b ≤ ((k : ℚ) - a) / b := by
      have : 1 / b < 0 := one_div_neg.mpr hn
      linarith
    rw [min_eq_right h1, max_eq_left h1, div_le_iff_of_neg hn, le_div_iff_of_neg hn]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> nlinarith
  · have h1 : ((k : ℚ) - a) / b ≤ ((k : ℚ) + 1 - a) / b := by
      have : 0 < 1 / b := one_div_pos.mpr hp
      linarith
    rw [min_eq_left h1, max_eq_right h1, div_le_iff₀ hp, le_div_iff₀ hp]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> nlinarith

theorem floorSeries_single (s q : Span) (a b : ℚ) (d : ℤ) (p : Poly)
    (hs : floorSeries s a b d = [⟨s, p⟩]) (hq : q.lower < q.upper)
    (h1 : s.lower ≤ q.lower) (h2 : q.upper ≤ s.upper) :
    floorSeries q a b d = [⟨q, p⟩] := by
  by_cases hb : b = 0
  · subst hb
    simp only [floorSeries, if_true] at hs ⊢
    have hp := congrArg (fun L => L.map (·.value)) hs
    simp only [onePiece, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    simp [onePiece, hp]
  · simp only [floorSeries, hb, if_false] at hs ⊢
    have hmem : (⟨s, p⟩ : Piece Poly) ∈ List.filterMap (floorPiece s a b d)
        (if 0 < b then GExpr.indices ⌊min (a + b * s.lower) (a + b * s.upper)⌋
          (⌈max (a + b * s.lower) (a + b * s.upper)⌉ - 1)
        else (GExpr.indices ⌊min (a + b * s.lower) (a + b * s.upper)⌋
          (⌈max (a + b * s.lower) (a + b * s.upper)⌉ - 1)).reverse) := by
      rw [hs]; simp
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hmem
    unfold floorPiece at hk
    by_cases hlt : max s.lower (min (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b)) <
        min s.upper (max (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b))
    · simp only [hlt, if_true, Option.some.injEq, Piece.mk.injEq] at hk
      obtain ⟨hk1, hk2⟩ := hk
      have hk3 : p = ⟨k, d, 0⟩ := hk2.symm
      cases s with
      | mk sl su =>
        simp only [Span.mk.injEq] at hk1
        obtain ⟨e1, e2⟩ := hk1
        simp only at h1 h2
        have c1 : min (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b) ≤ sl := by
          rw [← e1]; exact le_max_right _ _
        have c2 : su ≤ max (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b) := by
          rw [← e2]; exact min_le_right _ _
        have sl_le : sl ≤ su := by
          have := hlt; rw [e1, e2] at this; exact this.le
        have cl := (cell_iff a b hb k q.lower).mp
          ⟨by linarith [c1], by
            have := c2; exact le_trans (by linarith) c2⟩
        have cu := (cell_iff a b hb k q.upper).mp
          ⟨by linarith [c1], by
            have := c2; exact le_trans (by linarith) c2⟩
        obtain ⟨cl1, cl2⟩ := cl
        obtain ⟨cu1, cu2⟩ := cu
        have hne : a + b * q.lower ≠ a + b * q.upper := by
          intro h
          have : b * q.lower = b * q.upper := by linarith
          exact absurd (mul_left_cancel₀ hb this) (ne_of_lt hq)
        have hfl : ⌊min (a + b * q.lower) (a + b * q.upper)⌋ = k := by
          rw [Int.floor_eq_iff]
          constructor
          · exact le_min cl1 cu1
          · rcases lt_or_gt_of_ne hne with hh | hh
            · rw [min_eq_left hh.le]; linarith
            · rw [min_eq_right hh.le]; linarith
        have hce : ⌈max (a + b * q.lower) (a + b * q.upper)⌉ - 1 = k := by
          have : ⌈max (a + b * q.lower) (a + b * q.upper)⌉ = k + 1 := by
            rw [Int.ceil_eq_iff]
            push_cast
            constructor
            · rcases lt_or_gt_of_ne hne with hh | hh
              · rw [max_eq_right hh.le]; linarith
              · rw [max_eq_left hh.le]; linarith
            · exact max_le cl2 cu2
          omega
        rw [hfl, hce]
        have hidx : GExpr.indices k k = [k] := by simp [GExpr.indices]
        rw [hidx]
        split_ifs <;> simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.filterMap_cons, List.filterMap_nil]
        all_goals
          have hl : max q.lower (min (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b)) = q.lower :=
            max_eq_left (by linarith)
          have hu : min q.upper (max (((k : ℚ) - a) / b) (((k : ℚ) + 1 - a) / b)) = q.upper :=
            min_eq_left (by linarith)
          have hfp : floorPiece q a b d k = some ⟨q, p⟩ := by
            unfold floorPiece
            dsimp only
            rw [hl, hu, if_pos hq, hk3]
          rw [hfp]
    · simp [hlt] at hk

theorem residueSeries_single (P : ℚ) (env : List Poly) (s q : Span) (a : ReciprocalAffine) (v : Score)
    (hs : residueSeries P env s a = some [⟨s, v⟩]) (hq : q.lower < q.upper)
    (h1 : s.lower ≤ q.lower) (h2 : q.upper ≤ s.upper) :
    residueSeries P env q a = some [⟨q, v⟩] := by
  unfold residueSeries at hs ⊢
  cases hf : floorData P env a.toAffine with
  | none => simp [hf, bind, Option.bind] at hs
  | some t =>
    obtain ⟨b, c, d⟩ := t
    simp only [hf, bind, Option.bind, pure, Option.some.injEq] at hs ⊢
    cases hfs : floorSeries s b c d with
    | nil => simp [hfs, mapPieces] at hs
    | cons x xs =>
      cases xs with
      | cons y ys => simp [hfs, mapPieces] at hs
      | nil =>
        simp only [hfs, mapPieces, List.map_cons, List.map_nil, List.cons.injEq, and_true,
          Piece.mk.injEq] at hs
        obtain ⟨hs1, hs2⟩ := hs
        have hx : x = ⟨s, x.value⟩ := by
          rcases x with ⟨xs', xv⟩
          simp only at hs1 ⊢
          rw [hs1]
        rw [hx] at hfs
        have := floorSeries_single s q b c d x.value hfs hq h1 h2
        rw [this]
        simp only [mapPieces, List.map_cons, List.map_nil, hs2]


theorem floorSeries_lt (s : Span) (hs : s.lower < s.upper) (a b : ℚ) (d : ℤ) :
    ∀ p ∈ floorSeries s a b d, p.span.lower < p.span.upper := by
  intro p hp
  unfold floorSeries at hp
  by_cases hb : b = 0
  · simp only [hb, if_true, onePiece, List.mem_singleton] at hp
    subst hp; exact hs
  · simp only [hb, if_false] at hp
    have hp' : p ∈ List.filterMap (floorPiece s a b d)
        (GExpr.indices ⌊min (a + b * s.lower) (a + b * s.upper)⌋
          (⌈max (a + b * s.lower) (a + b * s.upper)⌉ - 1)) ∨
        p ∈ List.filterMap (floorPiece s a b d)
        (GExpr.indices ⌊min (a + b * s.lower) (a + b * s.upper)⌋
          (⌈max (a + b * s.lower) (a + b * s.upper)⌉ - 1)).reverse := by
      split_ifs at hp
      · exact Or.inl hp
      · exact Or.inr hp
    rcases hp' with hp' | hp'
    all_goals
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hp'
      unfold floorPiece at hk
      dsimp only at hk
      split_ifs at hk with hlt
      cases hk
      exact hlt

end CatalanCore.Uniform.Content.Generic.UR.TailCompiler
