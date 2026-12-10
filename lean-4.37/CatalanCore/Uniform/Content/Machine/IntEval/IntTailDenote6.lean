module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote5
public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailLayer

/-! # Tail series denotation, D6: cells

`combine_spec`: the overlay of tables into cells (a fold of overlays) is a tiling whose point value is
the list of the table values (`none` at a seam of any table).  `cell_of_window`: if adjacent cells
have distinct types, a window of constant type with seam-or-end endpoints is exactly one cell.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

open CatalanCore.Uniform.Content.Generic.UR.TailCompiler (Cov sat sat_cons sat_nil cov_map sat_map
  overlay_spec cov_one sat_in_piece sat_some_piece cov_mem cov_lt)

/-- All-or-nothing list of options. -/
def optL {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: xs => (optL xs).map (a :: ·)

theorem optL_snoc {α : Type} : ∀ (l : List (Option α)) (o : Option α),
    optL (l ++ [o]) = (match optL l, o with | some a, some b => some (a ++ [b]) | _, _ => none)
  | [], o => by cases o <;> simp [optL]
  | none :: l, o => by simp [optL]
  | some a :: l, o => by
    have := optL_snoc l o
    cases h1 : optL l <;> cases o <;> simp [optL, h1] at this ⊢ <;> simp [this]

theorem combine_spec (w : ISpan) (hw : w.Ok) (hlt : w.toSpan.lower < w.toSpan.upper) :
    ∀ (ss : List (ISer Bool)), (∀ s ∈ ss, SerOk s ∧ Cov w.toSpan.lower w.toSpan.upper (ser id s)) →
      SerOk (combineSer w ss) ∧ Cov w.toSpan.lower w.toSpan.upper (ser id (combineSer w ss)) ∧
      ∀ t, w.toSpan.lower < t → t < w.toSpan.upper →
        sat (ser id (combineSer w ss)) t = optL (ss.map fun s => sat (ser id s) t) := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨onePiece_ok _ _ hw, ?_, fun t t1 t2 => ?_⟩
    · simpa [combineSer, onePiece_ser] using cov_one hlt ([] : List Bool)
    · simp [combineSer, onePiece_ser, sat_cons, TailCompiler.onePiece, t1, t2, optL, sat_nil]
  | append_singleton ss s ih =>
    intro h
    obtain ⟨i1, i2, i3⟩ := ih (fun s' hs' => h s' (List.mem_append_left _ hs'))
    obtain ⟨hs1, hs2⟩ := h s (List.mem_append_right _ (List.mem_singleton_self _))
    have hfold : combineSer w (ss ++ [s]) =
        mapPieces (fun p => p.1 ++ [p.2]) (overlay (combineSer w ss) s) := by
      simp [combineSer, List.foldl_append]
    obtain ⟨ov1, ov2⟩ := overlay_ser id id (combineSer w ss) s i1 hs1
    rw [hfold]
    refine ⟨mapPieces_ok _ _ ov1, ?_, fun t t1 t2 => ?_⟩
    · have := mapPieces_ser (fun p : List Bool × Bool => p.1 ++ [p.2])
        (fun p : List Bool × Bool => p.1 ++ [p.2]) (Prod.map id id) id (fun a => rfl)
        (overlay (combineSer w ss) s)
      rw [this, ov2]
      exact cov_map _ (overlay_spec _ _ _ _ _ i2 hs2 le_rfl).1
    · have := mapPieces_ser (fun p : List Bool × Bool => p.1 ++ [p.2])
        (fun p : List Bool × Bool => p.1 ++ [p.2]) (Prod.map id id) id (fun a => rfl)
        (overlay (combineSer w ss) s)
      rw [this, ov2, sat_map, (overlay_spec _ _ _ _ _ i2 hs2 le_rfl).2 t t1 t2, i3 t t1 t2]
      simp only [List.map_append, List.map_cons, List.map_nil, optL_snoc]
      cases optL (ss.map fun s => sat (ser id s) t) <;> cases sat (ser id s) t <;> simp


open CatalanCore.Uniform.Content.Generic.UR.TailCompiler (Piece Series Span Cov.sat_le Cov.sat_ge Cov.le Cov.lt
  sat_none_of_upper)

/-- Adjacent pieces have distinct types. -/
def AdjD {α τ : Type} (typ : α → τ) : List (Piece α) → Prop
  | a :: b :: rest => typ a.value ≠ typ b.value ∧ AdjD typ (b :: rest)
  | _ => True

theorem adj_prev {α τ : Type} (typ : α → τ) {lo hi : ℚ} :
    ∀ {xs : Series α}, Cov lo hi xs → AdjD typ xs → ∀ c ∈ xs, c.span.lower ≠ lo →
      ∃ c' ∈ xs, c'.span.upper = c.span.lower ∧ typ c'.value ≠ typ c.value
  | [], _, _, c, hc, _ => by simp at hc
  | p :: ps, hcov, hadj, c, hc, hne => by
    obtain ⟨h1, h2, h3⟩ := hcov
    rcases List.mem_cons.mp hc with rfl | hc
    · exact absurd h1 hne
    · cases ps with
      | nil => simp at hc
      | cons q qs =>
        have h3' := h3
        obtain ⟨hq1, hq2, hq3⟩ := h3
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨p, List.mem_cons_self, hq1.symm, hadj.1⟩
        · have hl := (cov_mem hq3 c hc).1
          obtain ⟨c', hc', e1, e2⟩ := adj_prev typ h3' hadj.2 c (List.mem_cons_of_mem _ hc)
            (by intro h; linarith)
          exact ⟨c', List.mem_cons_of_mem _ hc', e1, e2⟩

theorem adj_next {α τ : Type} (typ : α → τ) {lo hi : ℚ} :
    ∀ {xs : Series α}, Cov lo hi xs → AdjD typ xs → ∀ c ∈ xs, c.span.upper ≠ hi →
      ∃ c' ∈ xs, c'.span.lower = c.span.upper ∧ typ c'.value ≠ typ c.value
  | [], _, _, c, hc, _ => by simp at hc
  | p :: ps, hcov, hadj, c, hc, hne => by
    obtain ⟨h1, h2, h3⟩ := hcov
    rcases List.mem_cons.mp hc with rfl | hc
    · cases ps with
      | nil =>
        have : c.span.upper = hi := h3
        exact absurd this hne
      | cons q qs =>
        exact ⟨q, List.mem_cons_of_mem _ List.mem_cons_self, h3.1, fun h => hadj.1 h.symm⟩
    · cases ps with
      | nil => simp at hc
      | cons q qs =>
        obtain ⟨c', hc', e1, e2⟩ := adj_next typ h3 hadj.2 c hc hne
        exact ⟨c', List.mem_cons_of_mem _ hc', e1, e2⟩

theorem cell_of_window {α τ : Type} (typ : α → τ) (u : Span) (cells : Series α)
    (hc : Cov u.lower u.upper cells) (hadj : AdjD typ cells) (w : Span) (τ0 : τ)
    (hlt : w.lower < w.upper) (h1 : u.lower ≤ w.lower) (h2 : w.upper ≤ u.upper)
    (eL : w.lower = u.lower ∨ sat cells w.lower = none)
    (eU : w.upper = u.upper ∨ sat cells w.upper = none)
    (ht : ∀ t, w.lower < t → t < w.upper → ∀ a, sat cells t = some a → typ a = τ0)
    (hex : ∃ t a, w.lower < t ∧ t < w.upper ∧ sat cells t = some a) :
    ∃ c ∈ cells, c.span = w ∧ typ c.value = τ0 := by
  obtain ⟨t0, a0, h01, h02, h03⟩ := hex
  obtain ⟨c, hcm, c1, c2, c3⟩ := sat_some_piece h03
  have hcb := cov_mem hc c hcm
  have hcl := cov_lt hc c hcm
  have htyp : typ c.value = τ0 := by rw [c3]; exact ht t0 h01 h02 a0 h03
  have hlow : c.span.lower = w.lower := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hs := sat_in_piece hc c hcm w.lower hh (by linarith)
      rcases eL with e | e
      · linarith [hcb.1]
      · rw [hs] at e; simp at e
    · obtain ⟨c', hc', e1, e2⟩ := adj_prev typ hc hadj c hcm (by intro h; linarith [hcb.1])
      have hc'lt := cov_lt hc c' hc'
      let t' := (max c'.span.lower w.lower + c.span.lower) / 2
      have ht1 : max c'.span.lower w.lower < t' := by
        have : max c'.span.lower w.lower < c.span.lower := max_lt (by linarith) hh
        simp only [t']; linarith
      have ht2 : t' < c.span.lower := by
        have : max c'.span.lower w.lower < c.span.lower := max_lt (by linarith) hh
        simp only [t']; linarith
      have hs := sat_in_piece hc c' hc' t' (lt_of_le_of_lt (le_max_left _ _) ht1) (by linarith)
      have := ht t' (lt_of_le_of_lt (le_max_right _ _) ht1) (by linarith) _ hs
      exact e2 (this.trans htyp.symm)
  have hupp : c.span.upper = w.upper := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh | hh
    · obtain ⟨c', hc', e1, e2⟩ := adj_next typ hc hadj c hcm (by intro h; linarith [hcb.2])
      have hc'lt := cov_lt hc c' hc'
      let t' := (c.span.upper + min c'.span.upper w.upper) / 2
      have hm : c.span.upper < min c'.span.upper w.upper := lt_min (by linarith) hh
      have ht1 : c.span.upper < t' := by simp only [t']; linarith
      have ht2 : t' < min c'.span.upper w.upper := by simp only [t']; linarith
      have hs := sat_in_piece hc c' hc' t' (by linarith) (lt_of_lt_of_le ht2 (min_le_left _ _))
      have := ht t' (by linarith) (lt_of_lt_of_le ht2 (min_le_right _ _)) _ hs
      exact e2 (this.trans htyp.symm)
    · have hs := sat_in_piece hc c hcm w.upper (by linarith) hh
      rcases eU with e | e
      · linarith [hcb.2]
      · rw [hs] at e; simp at e
  refine ⟨c, hcm, ?_, htyp⟩
  rcases c with ⟨⟨cl, cu⟩, cv⟩
  rcases w with ⟨wl, wu⟩
  simp only at hlow hupp ⊢
  rw [hlow, hupp]

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
