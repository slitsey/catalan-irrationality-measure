module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailDenote2

/-! # Tail series denotation, D3: sign decisions

`PhaseSigns.decisions a s strict` cuts `s` at the roots of the four rows and decides each piece.  On a piece
without interior root the decision is the pointwise `ddAt` of any interior point, so the series is a
tiling whose point evaluation is `ddAt` off the roots, and the decisions over a sub-window are the
restriction (`decisions_restrict`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.TailCompiler

variable {α β : Type}

/-! ### small facts on tilings -/

theorem cov_lt {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ x ∈ xs, x.span.lower < x.span.upper
  | [], _, x, hx => by simp at hx
  | p :: ps, h, x, hx => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h1]; exact h2
    · exact cov_lt h3 x hx

theorem sat_none_of_upper {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ x ∈ xs,
    sat xs x.span.upper = none
  | [], _, x, hx => by simp at hx
  | p :: ps, h, x, hx => by
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [sat_cons, if_neg (by intro hh; exact lt_irrefl _ hh.2)]
      exact Cov.sat_le h3 _ le_rfl
    · have hl := (cov_mem h3 x hx).1
      have hlt := cov_lt h3 x hx
      rw [sat_cons, if_neg (by intro hh; linarith [hh.2]), sat_none_of_upper h3 x hx]

theorem sat_find {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ t, lo < t → t < hi →
    (∀ x ∈ xs, t ≠ x.span.upper) → ∃ x ∈ xs, x.span.lower < t ∧ t < x.span.upper ∧
      sat xs t = some x.value
  | [], h, t, h1, h2, _ => by
    have : lo = hi := h
    linarith
  | p :: ps, h, t, h1, h2, hne => by
    obtain ⟨hp1, hp2, hp3⟩ := h
    by_cases ht : t < p.span.upper
    · refine ⟨p, List.mem_cons_self, by linarith, ht, ?_⟩
      rw [sat_cons, if_pos ⟨by linarith, ht⟩]
    · have hne' := hne p List.mem_cons_self
      have hlt : p.span.upper < t := lt_of_le_of_ne (not_lt.mp ht) (Ne.symm hne')
      obtain ⟨x, hx, a1, a2, a3⟩ := sat_find hp3 t hlt h2
        (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      refine ⟨x, List.mem_cons_of_mem _ hx, a1, a2, ?_⟩
      rw [sat_cons, if_neg (by intro hh; exact ht hh.2), a3]

def CovSp : ℚ → ℚ → List Span → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, w :: ws => w.lower = lo ∧ lo < w.upper ∧ CovSp w.upper hi ws

theorem cov_of_spans {lo hi : ℚ} : ∀ {xs : Series α} {ws : List Span},
    xs.map (·.span) = ws → CovSp lo hi ws → Cov lo hi xs
  | [], ws, hm, h => by
    subst hm; exact h
  | p :: ps, ws, hm, h => by
    subst hm
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, cov_of_spans rfl h3⟩

/-! ### insertion of seams -/

theorem insertSeam_mem (x : ℚ) : ∀ (L : List ℚ) (y : ℚ), y ∈ insertSeam x L ↔ y = x ∨ y ∈ L
  | [], y => by simp [insertSeam]
  | y0 :: ys, y => by
    unfold insertSeam
    by_cases h1 : x < y0
    · simp [h1]
    · by_cases h2 : x = y0
      · subst h2; simp [h1]
      · simp only [h1, h2, if_false, List.mem_cons]
        rw [insertSeam_mem x ys y]
        tauto

theorem insertSeam_pairwise (x : ℚ) : ∀ (L : List ℚ), L.Pairwise (· < ·) → (insertSeam x L).Pairwise (· < ·)
  | [], _ => by simp [insertSeam]
  | y0 :: ys, h => by
    unfold insertSeam
    have hp := List.pairwise_cons.mp h
    by_cases h1 : x < y0
    · simp only [h1, if_true]
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact h1.trans (hp.1 z hz)
    · by_cases h2 : x = y0
      · simp only [h1, h2, if_true]; rw [← h2] at h ⊢; simpa [h2] using h
      · have h3 : y0 < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        simp only [h1, h2, if_false]
        refine List.pairwise_cons.mpr ⟨?_, insertSeam_pairwise x ys hp.2⟩
        intro z hz
        rcases (insertSeam_mem x ys z).mp hz with rfl | hz
        · exact h3
        · exact hp.1 z hz

theorem foldr_insertSeam_mem (hi : ℚ) : ∀ (rs : List ℚ) (y : ℚ),
    y ∈ rs.foldr insertSeam [hi] ↔ y = hi ∨ y ∈ rs
  | [], y => by simp
  | r :: rs, y => by
    simp only [List.foldr_cons]
    rw [insertSeam_mem, foldr_insertSeam_mem hi rs y]
    simp only [List.mem_cons]
    tauto

theorem foldr_insertSeam_pairwise (hi : ℚ) : ∀ (rs : List ℚ), (rs.foldr insertSeam [hi]).Pairwise (· < ·)
  | [] => by simp
  | r :: rs => by
    simp only [List.foldr_cons]
    exact insertSeam_pairwise r _ (foldr_insertSeam_pairwise hi rs)

theorem cov_between : ∀ (L : List ℚ) (l hi : ℚ), (l :: L).Pairwise (· < ·) →
    (hi ∈ L ∨ (L = [] ∧ hi = l)) → (∀ y ∈ L, y ≤ hi) → CovSp l hi (betweenSeams (l :: L))
  | [], l, hi, _, h, _ => by
    rcases h with h | ⟨_, h⟩
    · simp at h
    · simp [betweenSeams, CovSp, h]
  | r :: rest, l, hi, hp, h, hle => by
    have hp' := List.pairwise_cons.mp hp
    have hlr : l < r := hp'.1 r List.mem_cons_self
    simp only [betweenSeams]
    refine ⟨rfl, hlr, ?_⟩
    apply cov_between rest r hi hp'.2 _ (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    rcases h with h | ⟨h, _⟩
    · rcases List.mem_cons.mp h with h | h
      · subst h
        right
        refine ⟨?_, rfl⟩
        cases rest with
        | nil => rfl
        | cons z zs =>
          exfalso
          have := hle z (by simp)
          have := (List.pairwise_cons.mp hp'.2).1 z List.mem_cons_self
          linarith
      · left; exact h
    · simp at h

/-! ### rows -/

theorem row_val (a : PhaseAffine) (p q t : ℚ) (hpq : p < q) :
    (q - p) * a.atQ t = (q - t) * a.atQ p + (t - p) * a.atQ q := by
  simp only [PhaseAffine.atQ]; ring

/-- No interior root means the endpoint values do not strictly straddle. -/
theorem seam_none_iff (a : PhaseAffine) (s : Span) (hs : s.lower < s.upper) (h : a.seam s = none) :
    ¬ (a.atQ s.lower < 0 ∧ 0 < a.atQ s.upper) ∧ ¬ (0 < a.atQ s.lower ∧ a.atQ s.upper < 0) := by
  unfold PhaseAffine.seam at h
  by_cases h0 : a.slope = 0
  · simp only [PhaseAffine.atQ, h0]
    constructor <;> (rintro ⟨h1, h2⟩; linarith)
  · rw [if_neg h0] at h
    simp only at h
    have hv : ¬ (s.lower < -a.intercept / a.slope ∧ -a.intercept / a.slope < s.upper) := by
      intro hh; simp [hh] at h
    simp only [PhaseAffine.atQ]
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [lt_div_iff_of_neg hn, div_lt_iff_of_neg hn] at hv
      constructor <;> (rintro ⟨h1, h2⟩; apply hv; constructor <;> nlinarith)
    · rw [lt_div_iff₀ hp, div_lt_iff₀ hp] at hv
      constructor <;> (rintro ⟨h1, h2⟩; apply hv; constructor <;> nlinarith)

theorem row_pt (a : PhaseAffine) (s : Span) (hs : s.lower < s.upper) (h : a.seam s = none) (t : ℚ)
    (ht1 : s.lower < t) (ht2 : t < s.upper) :
    (a.nonnegOver s = true ↔ 0 ≤ a.atQ t) ∧ (a.nonposOver s = true ↔ a.atQ t ≤ 0) ∧
    (a.posInside s = true ↔ 0 < a.atQ t) ∧ (a.negInside s = true ↔ a.atQ t < 0) := by
  obtain ⟨n1, n2⟩ := seam_none_iff a s hs h
  have hv := row_val a s.lower s.upper t hs
  have w1 : 0 < s.upper - t := by linarith
  have w2 : 0 < t - s.lower := by linarith
  have w3 : 0 < s.upper - s.lower := by linarith
  simp only [PhaseAffine.nonnegOver, PhaseAffine.nonposOver, PhaseAffine.posInside,
    PhaseAffine.negInside, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]
  have key : ∀ (u v w : ℚ), (s.upper - s.lower) * w = (s.upper - t) * u + (t - s.lower) * v → True := fun _ _ _ _ => trivial
  generalize a.atQ s.lower = u at *
  generalize a.atQ s.upper = v at *
  generalize a.atQ t = w at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩; nlinarith
    · intro h1
      constructor
      · by_contra hu; push_neg at hu
        have : v ≤ 0 := by by_contra hh; push_neg at hh; exact n1 ⟨hu, hh⟩
        nlinarith
      · by_contra hu; push_neg at hu
        have : u ≤ 0 := by by_contra hh; push_neg at hh; exact n2 ⟨hh, hu⟩
        nlinarith
  · constructor
    · rintro ⟨h1, h2⟩; nlinarith
    · intro h1
      constructor
      · by_contra hu; push_neg at hu
        have : 0 ≤ v := by by_contra hh; push_neg at hh; exact n2 ⟨hu, hh⟩
        nlinarith
      · by_contra hu; push_neg at hu
        have : 0 ≤ u := by by_contra hh; push_neg at hh; exact n1 ⟨hh, hu⟩
        nlinarith
  · constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩ <;> nlinarith
    · intro h1
      have h0 : 0 ≤ w := h1.le
      refine ⟨?_, ?_⟩
      · constructor
        · by_contra hu; push_neg at hu
          have : v ≤ 0 := by by_contra hh; push_neg at hh; exact n1 ⟨hu, hh⟩
          nlinarith
        · by_contra hu; push_neg at hu
          have : u ≤ 0 := by by_contra hh; push_neg at hh; exact n2 ⟨hh, hu⟩
          nlinarith
      · by_contra hh; push_neg at hh
        nlinarith
  · constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩ <;> nlinarith
    · intro h1
      have h0 : w ≤ 0 := h1.le
      refine ⟨?_, ?_⟩
      · constructor
        · by_contra hu; push_neg at hu
          have : 0 ≤ v := by by_contra hh; push_neg at hh; exact n2 ⟨hu, hh⟩
          nlinarith
        · by_contra hu; push_neg at hu
          have : 0 ≤ u := by by_contra hh; push_neg at hh; exact n1 ⟨hh, hu⟩
          nlinarith
      · by_contra hh; push_neg at hh
        nlinarith


/-! ### decisions -/

def PhaseSigns.roots (a : PhaseSigns) (s : Span) : List ℚ := a.rows.filterMap (PhaseAffine.seam s)

def PhaseSigns.ddAt (a : PhaseSigns) (strict : Bool) (t : ℚ) : Option Bool :=
  if (a.rows.all fun r => decide (0 ≤ r.atQ t)) && (!strict || decide (0 < a.constant.atQ t)) then some true
  else if (a.rows.all fun r => decide (r.atQ t ≤ 0)) && (strict || decide (a.constant.atQ t < 0))
    then some false else none

theorem mem_roots (a : PhaseSigns) (s : Span) (t : ℚ) :
    t ∈ a.roots s ↔ ∃ r ∈ a.rows, r.seam s = some t := by
  unfold PhaseSigns.roots; simp [List.mem_filterMap]

theorem seam_bounds (a : PhaseAffine) (s : Span) (v : ℚ) (h : a.seam s = some v) :
    s.lower < v ∧ v < s.upper := by
  unfold PhaseAffine.seam at h
  by_cases h0 : a.slope = 0
  · simp [h0] at h
  · rw [if_neg h0] at h
    simp only at h
    by_cases hh : s.lower < -a.intercept / a.slope ∧ -a.intercept / a.slope < s.upper
    · rw [if_pos hh] at h; cases h; exact hh
    · rw [if_neg hh] at h; simp at h

theorem seam_sub (a : PhaseAffine) (s v : Span) {x : ℚ} (h : a.seam s = some x) (h1 : v.lower < x) (h2 : x < v.upper) :
    a.seam v = some x := by
  unfold PhaseAffine.seam at h ⊢
  by_cases h0 : a.slope = 0
  · simp [h0] at h
  · rw [if_neg h0] at h ⊢
    simp only at h ⊢
    by_cases hh : s.lower < -a.intercept / a.slope ∧ -a.intercept / a.slope < s.upper
    · rw [if_pos hh] at h
      cases h
      rw [if_pos ⟨h1, h2⟩]
    · rw [if_neg hh] at h; simp at h

theorem seam_super (a : PhaseAffine) (s v : Span) {x : ℚ} (hv1 : s.lower ≤ v.lower) (hv2 : v.upper ≤ s.upper)
    (h : a.seam v = some x) : a.seam s = some x := by
  have hb := seam_bounds a v x h
  unfold PhaseAffine.seam at h ⊢
  by_cases h0 : a.slope = 0
  · simp [h0] at h
  · rw [if_neg h0] at h ⊢
    simp only at h ⊢
    by_cases hh : v.lower < -a.intercept / a.slope ∧ -a.intercept / a.slope < v.upper
    · rw [if_pos hh] at h
      cases h
      rw [if_pos ⟨by linarith [hh.1], by linarith [hh.2]⟩]
    · rw [if_neg hh] at h; simp at h

theorem decision_pt (a : PhaseSigns) (strict : Bool) (w : Span) (hw : w.lower < w.upper)
    (hno : ∀ r ∈ a.rows, r.seam w = none) (t : ℚ) (ht1 : w.lower < t) (ht2 : t < w.upper) :
    a.decision w strict = a.ddAt strict t := by
  have hc : a.constant ∈ a.rows := by simp [PhaseSigns.rows]
  have R := fun r (hr : r ∈ a.rows) => row_pt r w hw (hno r hr) t ht1 ht2
  have e1 : (a.rows.all fun b => b.nonnegOver w) = (a.rows.all fun r => decide (0 ≤ r.atQ t)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h r hr => ((R r hr).1).mp (h r hr), fun h r hr => ((R r hr).1).mpr (h r hr)⟩
  have e2 : (a.rows.all fun b => b.nonposOver w) = (a.rows.all fun r => decide (r.atQ t ≤ 0)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h r hr => ((R r hr).2.1).mp (h r hr), fun h r hr => ((R r hr).2.1).mpr (h r hr)⟩
  have e3 : a.constant.posInside w = decide (0 < a.constant.atQ t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (R _ hc).2.2.1
  have e4 : a.constant.negInside w = decide (a.constant.atQ t < 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (R _ hc).2.2.2
  unfold PhaseSigns.decision PhaseSigns.ddAt
  rw [e1, e2, e3, e4]

theorem trav_spec {γ : Type} (h : Span → Option γ) : ∀ (ws : List Span) (ys : Series γ),
    traverse (fun w => (h w).map (fun b => (⟨w, b⟩ : Piece γ))) ws = some ys →
    ys.map (·.span) = ws ∧ ∀ y ∈ ys, h y.span = some y.value
  | [], ys, hh => by
    simp only [traverse] at hh
    cases hh; simp
  | w :: ws, ys, hh => by
    simp only [traverse] at hh
    cases hw : h w with
    | none => simp [hw] at hh
    | some b =>
      cases hr : traverse (fun w => (h w).map (fun b => (⟨w, b⟩ : Piece γ))) ws with
      | none => simp [hw, hr] at hh
      | some rs =>
        simp only [hw, hr, Option.map_some, bind, Option.bind, pure] at hh
        cases hh
        obtain ⟨i1, i2⟩ := trav_spec h ws rs hr
        refine ⟨by simp [i1], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hw
        · exact i2 y hy

theorem trav_exists {γ : Type} (h : Span → Option γ) : ∀ (ws : List Span),
    (∀ w ∈ ws, ∃ b, h w = some b) →
    ∃ ys, traverse (fun w => (h w).map (fun b => (⟨w, b⟩ : Piece γ))) ws = some ys
  | [], _ => ⟨[], rfl⟩
  | w :: ws, hh => by
    obtain ⟨b, hb⟩ := hh w List.mem_cons_self
    obtain ⟨rs, hr⟩ := trav_exists h ws (fun w' hw' => hh w' (List.mem_cons_of_mem _ hw'))
    exact ⟨⟨w, b⟩ :: rs, by simp [traverse, hb, hr, bind, Option.bind, pure]⟩

theorem between_upper_mem : ∀ (L : List ℚ) (l : ℚ), ∀ w ∈ betweenSeams (l :: L), w.upper ∈ L
  | [], l, w, hw => by simp [betweenSeams] at hw
  | r :: rest, l, w, hw => by
    simp only [betweenSeams, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp
    · exact List.mem_cons_of_mem _ (between_upper_mem rest r w hw)

theorem between_mem_upper : ∀ (L : List ℚ) (l : ℚ), ∀ y ∈ L, ∃ w ∈ betweenSeams (l :: L), w.upper = y
  | [], l, y, hy => by simp at hy
  | r :: rest, l, y, hy => by
    simp only [betweenSeams]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨⟨l, y⟩, by simp, rfl⟩
    · obtain ⟨w, hw, he⟩ := between_mem_upper rest r y hy
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

theorem between_lower_mem : ∀ (L : List ℚ) (l : ℚ), ∀ w ∈ betweenSeams (l :: L), w.lower ∈ l :: L
  | [], l, w, hw => by simp [betweenSeams] at hw
  | r :: rest, l, w, hw => by
    simp only [betweenSeams, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp
    · exact List.mem_cons_of_mem _ (between_lower_mem rest r w hw)

theorem between_no_mem : ∀ (L : List ℚ) (l : ℚ), (l :: L).Pairwise (· < ·) →
    ∀ w ∈ betweenSeams (l :: L), ∀ y ∈ l :: L, ¬ (w.lower < y ∧ y < w.upper)
  | [], l, _, w, hw, y, hy => by simp [betweenSeams] at hw
  | r :: rest, l, hp, w, hw, y, hy => by
    have hp' := List.pairwise_cons.mp hp
    simp only [betweenSeams, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨h1, h2⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h2
      · have := (List.pairwise_cons.mp hp'.2).1 y hy
        simp only at h2; linarith
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · have hl := between_lower_mem rest r w hw
        have hrw : r ≤ w.lower := by
          rcases List.mem_cons.mp hl with h | h
          · exact h.ge
          · exact ((List.pairwise_cons.mp hp'.2).1 _ h).le
        rintro ⟨h1, h2⟩; linarith [hp'.1 r List.mem_cons_self]
      · exact between_no_mem rest r hp'.2 w hw y (List.mem_cons.mpr hy)


theorem between_lt : ∀ (L : List ℚ) (l : ℚ), (l :: L).Pairwise (· < ·) →
    ∀ w ∈ betweenSeams (l :: L), w.lower < w.upper
  | [], l, _, w, hw => by simp [betweenSeams] at hw
  | r :: rest, l, hp, w, hw => by
    have hp' := List.pairwise_cons.mp hp
    simp only [betweenSeams, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hp'.1 r List.mem_cons_self
    · exact between_lt rest r hp'.2 w hw

/-- The bounds list of `decisions`. -/
def PhaseSigns.bounds (a : PhaseSigns) (s : Span) : List ℚ := s.lower :: (a.roots s).foldr insertSeam [s.upper]

theorem bounds_facts (a : PhaseSigns) (s : Span) (hs : s.lower < s.upper) :
    (a.bounds s).Pairwise (· < ·) ∧ s.upper ∈ (a.roots s).foldr insertSeam [s.upper] ∧
    (∀ y ∈ (a.roots s).foldr insertSeam [s.upper], y ≤ s.upper) ∧
    (∀ y ∈ (a.roots s).foldr insertSeam [s.upper], y = s.upper ∨ y ∈ a.roots s) := by
  have hr : ∀ y ∈ a.roots s, s.lower < y ∧ y < s.upper := by
    intro y hy
    obtain ⟨r, _, hr⟩ := (mem_roots a s y).mp hy
    exact seam_bounds r s y hr
  have hm := foldr_insertSeam_mem s.upper (a.roots s)
  refine ⟨?_, (hm s.upper).mpr (Or.inl rfl), ?_, fun y hy => (hm y).mp hy⟩
  · unfold PhaseSigns.bounds
    refine List.pairwise_cons.mpr ⟨?_, foldr_insertSeam_pairwise s.upper _⟩
    intro y hy
    rcases (hm y).mp hy with rfl | hy
    · exact hs
    · exact (hr y hy).1
  · intro y hy
    rcases (hm y).mp hy with rfl | hy
    · exact le_rfl
    · exact (hr y hy).2.le

theorem decisions_spec (a : PhaseSigns) (s : Span) (strict : Bool) (hs : s.lower < s.upper)
    (ys : Series Bool) (h : a.decisions s strict = some ys) :
    Cov s.lower s.upper ys ∧ ∀ t, s.lower < t → t < s.upper →
      (t ∈ a.roots s → sat ys t = none) ∧
      (t ∉ a.roots s → ∃ b, a.ddAt strict t = some b ∧ sat ys t = some b) := by
  obtain ⟨hp, hhi, hle, hmem⟩ := bounds_facts a s hs
  unfold PhaseSigns.decisions at h
  change traverse (fun w => (a.decision w strict).map (fun b => (⟨w, b⟩ : Piece Bool)))
    (betweenSeams (a.bounds s)) = some ys at h
  obtain ⟨i1, i2⟩ := trav_spec (fun w => a.decision w strict) _ ys h
  have hcov : Cov s.lower s.upper ys :=
    cov_of_spans i1 (cov_between _ s.lower s.upper hp (Or.inl hhi) hle)
  refine ⟨hcov, fun t ht1 ht2 => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have htm : t ∈ (a.roots s).foldr insertSeam [s.upper] := by
      rw [foldr_insertSeam_mem]; exact Or.inr hr
    obtain ⟨w, hw0, he⟩ := between_mem_upper _ s.lower t htm
    have hw : w ∈ betweenSeams (a.bounds s) := hw0
    rw [← i1] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [← he]
    exact sat_none_of_upper hcov x hx
  · have hne : ∀ x ∈ ys, t ≠ x.span.upper := by
      intro x hx he
      have hw : x.span ∈ betweenSeams (a.bounds s) := by rw [← i1]; exact List.mem_map_of_mem hx
      have := between_upper_mem _ s.lower x.span hw
      rw [← he] at this
      rcases (hmem t this) with h1 | h1
      · linarith
      · exact hr h1
    obtain ⟨x, hx, a1, a2, a3⟩ := sat_find hcov t ht1 ht2 hne
    have hw : x.span ∈ betweenSeams (a.bounds s) := by rw [← i1]; exact List.mem_map_of_mem hx
    have hno : ∀ r ∈ a.rows, r.seam x.span = none := by
      intro r hr0
      by_contra hsm
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hsm
      have hvb := seam_bounds r x.span v hv
      have hcs := (cov_mem hcov x hx)
      have hsv : r.seam s = some v := seam_super r s x.span hcs.1 hcs.2 hv
      have hvr : v ∈ a.roots s := (mem_roots a s v).mpr ⟨r, hr0, hsv⟩
      have hvm : v ∈ a.bounds s := by
        unfold PhaseSigns.bounds
        exact List.mem_cons_of_mem _ ((foldr_insertSeam_mem _ _ _).mpr (Or.inr hvr))
      exact between_no_mem _ s.lower hp x.span hw v hvm hvb
    have hd := decision_pt a strict x.span (cov_lt hcov x hx) hno t a1 a2
    have hx2 := i2 x hx
    refine ⟨x.value, ?_, a3⟩
    rw [← hd]; exact hx2

theorem decisions_exists (a : PhaseSigns) (s : Span) (strict : Bool) (hs : s.lower < s.upper)
    (hd : ∀ t, s.lower < t → t < s.upper → t ∉ a.roots s → a.ddAt strict t ≠ none) :
    ∃ ys, a.decisions s strict = some ys := by
  obtain ⟨hp, hhi, hle, hmem⟩ := bounds_facts a s hs
  unfold PhaseSigns.decisions
  change ∃ ys, traverse (fun w => (a.decision w strict).map (fun b => (⟨w, b⟩ : Piece Bool)))
    (betweenSeams (a.bounds s)) = some ys
  apply trav_exists
  intro w hw
  have hcsp := cov_between _ s.lower s.upper hp (Or.inl hhi) hle
  have hwl := between_lower_mem _ s.lower w hw
  have hwu := between_upper_mem _ s.lower w hw
  have hl1 : s.lower ≤ w.lower := by
    rcases List.mem_cons.mp hwl with h | h
    · exact h.ge
    · exact ((List.pairwise_cons.mp hp).1 _ h).le
  have hu1 : w.upper ≤ s.upper := hle _ hwu
  have hwlt : w.lower < w.upper := between_lt _ s.lower hp w hw
  have hno : ∀ r ∈ a.rows, r.seam w = none := by
    intro r hr0
    by_contra hsm
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hsm
    have hvb := seam_bounds r w v hv
    have hsv : r.seam s = some v := seam_super r s w hl1 hu1 hv
    have hvr : v ∈ a.roots s := (mem_roots a s v).mpr ⟨r, hr0, hsv⟩
    have hvm : v ∈ a.bounds s := by
      unfold PhaseSigns.bounds
      exact List.mem_cons_of_mem _ ((foldr_insertSeam_mem _ _ _).mpr (Or.inr hvr))
    exact between_no_mem _ s.lower hp w hw v hvm hvb
  have tm := (w.lower + w.upper) / 2
  have htm1 : w.lower < (w.lower + w.upper) / 2 := by linarith
  have htm2 : (w.lower + w.upper) / 2 < w.upper := by linarith
  have hnr : (w.lower + w.upper) / 2 ∉ a.roots s := by
    intro hr
    have hvm : (w.lower + w.upper) / 2 ∈ a.bounds s := by
      unfold PhaseSigns.bounds
      exact List.mem_cons_of_mem _ ((foldr_insertSeam_mem _ _ _).mpr (Or.inr hr))
    exact between_no_mem _ s.lower hp w hw _ hvm ⟨htm1, htm2⟩
  have hne := hd _ (by linarith) (by linarith) hnr
  rw [decision_pt a strict w hwlt hno _ htm1 htm2]
  cases h : a.ddAt strict ((w.lower + w.upper) / 2) with
  | none => exact absurd h hne
  | some b => exact ⟨b, rfl⟩


theorem roots_restrict (a : PhaseSigns) (s v : Span) (h1 : s.lower ≤ v.lower) (h2 : v.upper ≤ s.upper)
    (t : ℚ) (ht1 : v.lower < t) (ht2 : t < v.upper) : t ∈ a.roots v ↔ t ∈ a.roots s := by
  constructor
  · intro h
    obtain ⟨r, hr, hs⟩ := (mem_roots a v t).mp h
    exact (mem_roots a s t).mpr ⟨r, hr, seam_super r s v h1 h2 hs⟩
  · intro h
    obtain ⟨r, hr, hs⟩ := (mem_roots a s t).mp h
    exact (mem_roots a v t).mpr ⟨r, hr, seam_sub r s v hs ht1 ht2⟩

/-- **Restriction.** Sign decisions over a sub-window are the restriction of the decisions over the window. -/
theorem decisions_restrict (a : PhaseSigns) (s v : Span) (strict : Bool) (hv : v.lower < v.upper)
    (h1 : s.lower ≤ v.lower) (h2 : v.upper ≤ s.upper) (ys : Series Bool)
    (h : a.decisions s strict = some ys) :
    ∃ ys', a.decisions v strict = some ys' ∧ ∀ t, v.lower < t → t < v.upper → sat ys' t = sat ys t := by
  have hs : s.lower < s.upper := by linarith
  obtain ⟨c0, d0⟩ := decisions_spec a s strict hs ys h
  have hex : ∃ ys', a.decisions v strict = some ys' := by
    apply decisions_exists a v strict hv
    intro t ht1 ht2 hnr
    have hns : t ∉ a.roots s := fun hh => hnr ((roots_restrict a s v h1 h2 t ht1 ht2).mpr hh)
    obtain ⟨b, hb, _⟩ := (d0 t (by linarith) (by linarith)).2 hns
    rw [hb]; simp
  obtain ⟨ys', hys'⟩ := hex
  refine ⟨ys', hys', fun t ht1 ht2 => ?_⟩
  obtain ⟨c1, d1⟩ := decisions_spec a v strict hv ys' hys'
  by_cases hr : t ∈ a.roots v
  · rw [(d1 t ht1 ht2).1 hr, (d0 t (by linarith) (by linarith)).1
      ((roots_restrict a s v h1 h2 t ht1 ht2).mp hr)]
  · have hns : t ∉ a.roots s := fun hh => hr ((roots_restrict a s v h1 h2 t ht1 ht2).mpr hh)
    obtain ⟨b, hb, hb2⟩ := (d1 t ht1 ht2).2 hr
    obtain ⟨b', hb', hb2'⟩ := (d0 t (by linarith) (by linarith)).2 hns
    rw [hb2, hb2']
    rw [hb] at hb'
    cases hb'; rfl


theorem sat_in_piece {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ x ∈ xs, ∀ t,
    x.span.lower < t → t < x.span.upper → sat xs t = some x.value
  | [], _, x, hx, _, _, _ => by simp at hx
  | p :: ps, h, x, hx, t, h1, h2 => by
    obtain ⟨hp1, hp2, hp3⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [sat_cons, if_pos ⟨h1, h2⟩]
    · have hl := (cov_mem hp3 x hx).1
      rw [sat_cons, if_neg (by intro hh; linarith [hh.2]), sat_in_piece hp3 x hx t h1 h2]

theorem sat_some_piece : ∀ {xs : Series α} {t : ℚ} {b : α}, sat xs t = some b →
    ∃ p ∈ xs, p.span.lower < t ∧ t < p.span.upper ∧ p.value = b
  | [], t, b, h => by simp [sat_nil] at h
  | p :: ps, t, b, h => by
    rw [sat_cons] at h
    by_cases hh : p.span.lower < t ∧ t < p.span.upper
    · rw [if_pos hh] at h
      exact ⟨p, List.mem_cons_self, hh.1, hh.2, Option.some.inj h⟩
    · rw [if_neg hh] at h
      obtain ⟨q, hq, h1, h2, h3⟩ := sat_some_piece h
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2, h3⟩

theorem cov_endpoints {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ x ∈ xs,
    (x.span.lower = lo ∨ (lo < x.span.lower ∧ x.span.lower < hi ∧ sat xs x.span.lower = none)) ∧
    (x.span.upper = hi ∨ (lo < x.span.upper ∧ x.span.upper < hi ∧ sat xs x.span.upper = none))
  | [], _, x, hx => by simp at hx
  | p :: ps, h, x, hx => by
    have h' := h
    obtain ⟨hp1, hp2, hp3⟩ := h
    have hle := hp3.le
    have hxlt := cov_lt h' x hx
    have hxb := cov_mem h' x hx
    have hseam : sat (p :: ps) p.span.upper = none := sat_none_of_upper h' p List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Or.inl hp1, ?_⟩
      rcases eq_or_lt_of_le hle with he | hlt
      · exact Or.inl he
      · exact Or.inr ⟨hp2, hlt, hseam⟩
    · obtain ⟨i1, i2⟩ := cov_endpoints hp3 x hx
      have hl := (cov_mem hp3 x hx).1
      refine ⟨?_, ?_⟩
      · rcases i1 with he | ⟨a1, a2, a3⟩
        · right; exact ⟨by linarith, by linarith, by rw [he]; exact hseam⟩
        · right
          refine ⟨by linarith, a2, ?_⟩
          rw [sat_cons, if_neg (by intro hh; linarith [hh.2]), a3]
      · rcases i2 with he | ⟨a1, a2, a3⟩
        · exact Or.inl he
        · right
          refine ⟨by linarith, a2, ?_⟩
          rw [sat_cons, if_neg (by intro hh; linarith [hh.2]), a3]

end CatalanCore.Uniform.Content.Generic.UR.TailCompiler
