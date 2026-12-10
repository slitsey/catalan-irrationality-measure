module

public import CatalanCore.Uniform.Content.Machine.TailEmit

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

namespace TailCompiler

/-! ## Cover infrastructure -/

theorem pcov_append {α : Type} (xs ys : Series α) (L m R : ℚ)
    (h1 : checkCover m L xs = true) (h2 : checkCover R m ys = true) :
    checkCover R L (xs ++ ys) = true := by
  induction xs generalizing L with
  | nil =>
    simp only [checkCover, decide_eq_true_eq] at h1
    subst h1; simpa using h2
  | cons x xs ih =>
    simp only [checkCover, Bool.and_eq_true, List.cons_append] at h1 ⊢
    exact ⟨h1.1, ih _ h1.2⟩

theorem pcov_bounds {α : Type} (xs : Series α) (L R : ℚ)
    (h : checkCover R L xs = true) :
    L ≤ R ∧ ∀ a ∈ xs, L ≤ a.span.lower ∧ a.span.upper ≤ R ∧ a.span.lower < a.span.upper := by
  induction xs generalizing L with
  | nil =>
    simp only [checkCover, decide_eq_true_eq] at h
    exact ⟨le_of_eq h, by simp⟩
  | cons a xs ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hLower, hWidth⟩, hTail⟩ := h
    have ht := ih a.span.upper hTail
    refine ⟨hWidth.le.trans ht.1, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨le_of_eq hLower, ht.1, by simpa only [← hLower] using hWidth⟩
    · have hh := ht.2 z hz
      exact ⟨hWidth.le.trans hh.1, hh.2.1, hh.2.2⟩

theorem pcov_map {α β : Type} (f : α → β) (xs : Series α) (L R : ℚ) :
    checkCover R L (mapPieces f xs) = checkCover R L xs := by
  induction xs generalizing L with
  | nil => rfl
  | cons a xs ih =>
    simp only [mapPieces] at ih
    simp only [mapPieces, List.map_cons, checkCover]
    rw [ih]

theorem pcov_one (s : Span) (hs : s.lower < s.upper) {α : Type} (a : α) :
    checkCover s.upper s.lower (onePiece s a) = true := by
  simp [onePiece, checkCover, hs]

/-- Refining every piece of a cover by a cover of the piece gives a cover. -/
theorem prefine_cov {α β : Type} (Q : β → Prop) (f : Span → α → Option (Series β)) :
    ∀ (xs : Series α) (L R : ℚ), checkCover R L xs = true →
      (∀ x ∈ xs, ∃ ys, f x.span x.value = some ys ∧
        checkCover x.span.upper x.span.lower ys = true ∧ ∀ y ∈ ys, Q y.value) →
      ∃ zs, refinePieces f xs = some zs ∧ checkCover R L zs = true ∧ ∀ z ∈ zs, Q z.value := by
  intro xs
  induction xs with
  | nil =>
    intro L R h _
    have : L = R := by simpa [checkCover] using h
    subst this
    exact ⟨[], by simp [refinePieces, traverse], by simp [checkCover], by simp⟩
  | cons x xs ih =>
    intro L R h hf
    have hb := pcov_bounds _ _ _ h
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hL, hlt⟩, htl⟩ := h
    obtain ⟨ys, hy, hcy, hQ⟩ := hf x List.mem_cons_self
    obtain ⟨zs, hz, hcz, hQz⟩ := ih x.span.upper R htl
      (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    have hbx := (pcov_bounds _ _ _ hcy)
    have hxb := hb.2 x List.mem_cons_self
    have hall : ys.all (fun y => x.span.contains y.span) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      simp only [Span.contains, decide_eq_true_eq]
      exact ⟨(hbx.2 a ha).1, (hbx.2 a ha).2.1⟩
    unfold refinePieces at hz ⊢
    obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.mp hz
    refine ⟨ys ++ ts.flatten, ?_, ?_, ?_⟩
    · simp only [Option.bind_eq_bind] at hts
      simp only [traverse, hy, hall, Option.bind_eq_bind, Option.bind_some, ite_true]
      rw [hts]; rfl
    · rw [hL]; exact pcov_append _ _ _ _ _ hcy hcz
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hQ z hz
      · exact hQz z hz

/-! ## Overlay -/

theorem poverlayRow_cov {α β : Type} (x : Piece α) :
    ∀ (ys : Series β) (c R : ℚ), x.span.lower < x.span.upper → x.span.upper ≤ R →
      c < x.span.upper → checkCover R c ys = true →
      checkCover x.span.upper (max x.span.lower c) (overlayRow x ys).1 = true ∧
      ∃ m, m ≤ x.span.upper ∧ checkCover R m (overlayRow x ys).2 = true := by
  intro ys
  induction ys with
  | nil =>
    intro c R hx hxR hc hy
    have : c = R := by simpa [checkCover] using hy
    exfalso; linarith
  | cons y ys ih =>
    intro c R hx hxR hc hy
    have hy0 := hy
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨⟨hcy, hylt⟩, htl⟩ := hy
    by_cases h1 : y.span.upper ≤ x.span.lower
    · obtain ⟨ih1, ih2⟩ := ih y.span.upper R hx hxR (by linarith) htl
      simp only [overlayRow, h1, if_true]
      rw [max_eq_left (by linarith : c ≤ x.span.lower)]
      rw [max_eq_left h1] at ih1
      exact ⟨ih1, ih2⟩
    · by_cases h2 : x.span.upper ≤ y.span.lower
      · exfalso; linarith
      · have h1' : x.span.lower < y.span.upper := not_le.mp h1
        have h2' : y.span.lower < x.span.upper := not_le.mp h2
        by_cases h3 : x.span.upper < y.span.upper
        · have hmin : min x.span.upper y.span.upper = x.span.upper := min_eq_left h3.le
          simp only [overlayRow, h1, h2, h3, if_false, if_true]
          refine ⟨?_, c, hc.le, hy0⟩
          simp [checkCover, hmin, hcy, hx, h2']
        · by_cases h4 : x.span.upper = y.span.upper
          · have hmin : min x.span.upper y.span.upper = x.span.upper := min_eq_left h4.le
            have h6 : ¬ y.span.upper ≤ y.span.lower := not_le.mpr (by linarith)
            simp only [overlayRow, h1, h2, h3, h4, h6, lt_self_iff_false, ite_false, ite_true]
            refine ⟨?_, y.span.upper, le_refl _, htl⟩
            simp [checkCover, hmin, hcy, hx, h2']
            exact ⟨h1', by linarith⟩
          · have h5 : y.span.upper < x.span.upper :=
              lt_of_le_of_ne (not_lt.mp h3) (fun h => h4 h.symm)
            obtain ⟨ih1, ih2⟩ := ih y.span.upper R hx hxR h5 htl
            rw [max_eq_right h1'.le] at ih1
            rcases hr : overlayRow x ys with ⟨out, rest⟩
            rw [hr] at ih1 ih2
            simp only [overlayRow, h1, h2, h3, h4, if_false, hr]
            have hmin : min x.span.upper y.span.upper = y.span.upper := min_eq_right h5.le
            refine ⟨?_, ih2⟩
            have hml : max x.span.lower y.span.lower < y.span.upper := max_lt h1' (by linarith)
            simp [checkCover, hmin, hcy, hml, ih1]

theorem poverlay_cov {α β : Type} : ∀ (xs : Series α) (ys : Series β) (c L R : ℚ),
    checkCover R L xs = true → c ≤ L → checkCover R c ys = true →
      checkCover R L (overlay xs ys) = true
  | [], ys, c, L, R, hx, _, _ => by
    have : L = R := by simpa [checkCover] using hx
    simp [overlay, checkCover, this]
  | x::xs, ys, c, L, R, hx, hcL, hy => by
    have hb := pcov_bounds _ _ _ hx
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨hL, hlt⟩, htl⟩ := hx
    have hxR := (hb.2 x List.mem_cons_self).2.1
    subst hL
    obtain ⟨h1, m, hm, hm2⟩ := poverlayRow_cov x ys c R hlt hxR (by linarith) hy
    rcases hr : overlayRow x ys with ⟨out, rest⟩
    rw [hr] at h1 hm2
    have := poverlay_cov xs rest m x.span.upper R htl hm hm2
    simp only [overlay, hr]
    exact pcov_append _ _ _ x.span.upper _ (by rwa [max_eq_left hcL] at h1) this

theorem poverlayRow_origin {α β : Type} (x : Piece α) :
    ∀ (ys : Series β),
      (∀ p ∈ (overlayRow x ys).1, ∃ y ∈ ys, p.value = (x.value, y.value)) ∧
      (∀ r ∈ (overlayRow x ys).2, r ∈ ys) := by
  intro ys
  induction ys with
  | nil => simp [overlayRow]
  | cons y ys ih =>
    rcases hr : overlayRow x ys with ⟨out, rest⟩
    rw [hr] at ih
    simp only [overlayRow, hr]
    split_ifs
    · exact ⟨fun p hp => by
        obtain ⟨y', hy', h⟩ := ih.1 p hp
        exact ⟨y', List.mem_cons_of_mem _ hy', h⟩,
        fun r hr' => List.mem_cons_of_mem _ (ih.2 r hr')⟩
    · simp
    · exact ⟨fun p hp => ⟨y, List.mem_cons_self, by simp at hp; subst hp; rfl⟩,
        fun r hr' => hr'⟩
    · exact ⟨fun p hp => ⟨y, List.mem_cons_self, by simp at hp; subst hp; rfl⟩,
        fun r hr' => List.mem_cons_of_mem _ hr'⟩
    · refine ⟨fun p hp => ?_, fun r hr' => List.mem_cons_of_mem _ (ih.2 r hr')⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨y, List.mem_cons_self, rfl⟩
      · obtain ⟨y', hy', h⟩ := ih.1 p hp
        exact ⟨y', List.mem_cons_of_mem _ hy', h⟩

theorem poverlay_origin {α β : Type} : ∀ (xs : Series α) (ys : Series β),
    ∀ p ∈ overlay xs ys, ∃ a ∈ xs, ∃ b ∈ ys, p.value = (a.value, b.value)
  | [], ys, p, hp => by simp [overlay] at hp
  | x::xs, ys, p, hp => by
    have ho := poverlayRow_origin x ys
    rcases hr : overlayRow x ys with ⟨out, rest⟩
    rw [hr] at ho
    simp only [overlay, hr, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨y, hy, h⟩ := ho.1 p hp
      exact ⟨x, List.mem_cons_self, y, hy, h⟩
    · obtain ⟨a, ha, b, hb, h⟩ := poverlay_origin xs rest p hp
      exact ⟨a, List.mem_cons_of_mem _ ha, b, ho.2 b hb, h⟩

theorem poverlay_prop {α β : Type} (A : α → Prop) (B : β → Prop) (Q : α × β → Prop)
    (hQ : ∀ a b, A a → B b → Q (a, b)) (xs : Series α) (ys : Series β)
    (hA : ∀ x ∈ xs, A x.value) (hB : ∀ y ∈ ys, B y.value) :
    ∀ p ∈ overlay xs ys, Q p.value := by
  intro p hp
  obtain ⟨a, ha, b, hb, h⟩ := poverlay_origin xs ys p hp
  rw [h]; exact hQ _ _ (hA a ha) (hB b hb)

/-! ## Phase decisions when only the constant row is nonzero -/

theorem pzero_row (w : Span) (f : PhaseAffine) (h1 : f.intercept = 0) (h2 : f.slope = 0) :
    f.nonnegOver w = true ∧ f.nonposOver w = true := by
  simp [PhaseAffine.nonnegOver, PhaseAffine.nonposOver, PhaseAffine.atQ, h1, h2]

theorem pzero_seam (s : Span) (f : PhaseAffine) (h : f.slope = 0) : f.seam s = none := by
  simp [PhaseAffine.seam, h]

theorem pdecision_some (a : PhaseSigns) (w : Span) (strict : Bool)
    (h1 : a.linear.intercept = 0 ∧ a.linear.slope = 0)
    (h2 : a.quadratic.intercept = 0 ∧ a.quadratic.slope = 0)
    (h3 : a.cubic.intercept = 0 ∧ a.cubic.slope = 0)
    (hf : (0 ≤ a.constant.atQ w.lower ∧ 0 ≤ a.constant.atQ w.upper) ∨
      (a.constant.atQ w.lower ≤ 0 ∧ a.constant.atQ w.upper ≤ 0)) :
    ∃ b, a.decision w strict = some b := by
  obtain ⟨n1, p1⟩ := pzero_row w _ h1.1 h1.2
  obtain ⟨n2, p2⟩ := pzero_row w _ h2.1 h2.2
  obtain ⟨n3, p3⟩ := pzero_row w _ h3.1 h3.2
  unfold PhaseSigns.decision
  simp only [PhaseSigns.rows, List.all_cons, List.all_nil, n1, p1, n2, p2, n3, p3,
    Bool.and_true, Bool.true_and]
  simp only [PhaseAffine.nonnegOver, PhaseAffine.nonposOver, PhaseAffine.posInside,
    PhaseAffine.negInside, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  set u := a.constant.atQ w.lower
  set v := a.constant.atQ w.upper
  cases strict
  · by_cases hn : 0 ≤ u ∧ 0 ≤ v
    · exact ⟨true, by simp [hn]⟩
    · have hp : u ≤ 0 ∧ v ≤ 0 := hf.resolve_left hn
      have hneg : u < 0 ∨ v < 0 := by
        by_contra hc
        push_neg at hc
        exact hn hc
      exact ⟨false, by simp [hn, hp, hneg]⟩
  · by_cases hpos : (0 ≤ u ∧ 0 ≤ v) ∧ (0 < u ∨ 0 < v)
    · exact ⟨true, by simp [hpos]⟩
    · have hp : u ≤ 0 ∧ v ≤ 0 := by
        rcases hf with hf | hf
        · by_contra hc
          apply hpos
          refine ⟨hf, ?_⟩
          by_contra hc2
          push_neg at hc2
          exact hc ⟨hc2.1, hc2.2⟩
        · exact hf
      exact ⟨false, by simp [hpos, hp]⟩

theorem pseam_none_sign (f : PhaseAffine) (s : Span) (hs : s.lower < s.upper)
    (h : f.seam s = none) :
    (0 ≤ f.atQ s.lower ∧ 0 ≤ f.atQ s.upper) ∨ (f.atQ s.lower ≤ 0 ∧ f.atQ s.upper ≤ 0) := by
  by_cases hz : f.slope = 0
  · simp only [PhaseAffine.atQ, hz, zero_mul, add_zero]
    rcases le_total 0 f.intercept with h0 | h0
    · exact Or.inl ⟨h0, h0⟩
    · exact Or.inr ⟨h0, h0⟩
  · simp only [PhaseAffine.seam, hz, if_false] at h
    have hv : f.slope * (-f.intercept / f.slope) = -f.intercept := by field_simp
    set v := -f.intercept / f.slope with hvdef
    have h' : ¬ (s.lower < v ∧ v < s.upper) := by
      intro hc; simp [hc] at h
    simp only [PhaseAffine.atQ]
    rcases lt_or_gt_of_ne hz with hn | hp
    · -- decreasing
      by_cases hl : 0 < f.intercept + f.slope * s.lower
      · left
        have hlv : s.lower < v := by
          by_contra hc; push_neg at hc
          nlinarith
        have huv : s.upper ≤ v := by
          by_contra hc; push_neg at hc
          exact h' ⟨hlv, hc⟩
        refine ⟨hl.le, ?_⟩
        nlinarith
      · right
        push_neg at hl
        refine ⟨hl, ?_⟩
        nlinarith
    · -- increasing
      by_cases hl : f.intercept + f.slope * s.lower < 0
      · right
        have hlv : s.lower < v := by
          by_contra hc; push_neg at hc
          nlinarith
        have huv : s.upper ≤ v := by
          by_contra hc; push_neg at hc
          exact h' ⟨hlv, hc⟩
        refine ⟨hl.le, ?_⟩
        nlinarith
      · left
        push_neg at hl
        refine ⟨hl, ?_⟩
        nlinarith

theorem pseam_some_val (f : PhaseAffine) (s : Span) {v : ℚ} (h : f.seam s = some v) :
    s.lower < v ∧ v < s.upper ∧ f.atQ v = 0 := by
  by_cases hz : f.slope = 0
  · simp [PhaseAffine.seam, hz] at h
  · simp only [PhaseAffine.seam, hz, if_false] at h
    by_cases hc : s.lower < -f.intercept / f.slope ∧ -f.intercept / f.slope < s.upper
    · simp only [hc, and_self, if_true, Option.some.injEq] at h
      subst h
      refine ⟨hc.1, hc.2, ?_⟩
      simp only [PhaseAffine.atQ]
      field_simp
      ring
    · simp [hc] at h

theorem psigns_cover (a : PhaseSigns) (s : Span) (hs : s.lower < s.upper) (strict : Bool)
    (h1 : a.linear.intercept = 0 ∧ a.linear.slope = 0)
    (h2 : a.quadratic.intercept = 0 ∧ a.quadratic.slope = 0)
    (h3 : a.cubic.intercept = 0 ∧ a.cubic.slope = 0) :
    ∃ xs, a.decisions s strict = some xs ∧ checkCover s.upper s.lower xs = true := by
  have hroots : a.rows.filterMap (PhaseAffine.seam s) = (a.constant.seam s).toList := by
    have e1 := pzero_seam s _ h1.2
    have e2 := pzero_seam s _ h2.2
    have e3 := pzero_seam s _ h3.2
    rcases hsm : a.constant.seam s with _ | v <;>
      simp [PhaseSigns.rows, List.filterMap_cons, hsm, e1, e2, e3]
  unfold PhaseSigns.decisions
  rw [hroots]
  rcases hsm : a.constant.seam s with _ | v
  · obtain ⟨b, hb⟩ := pdecision_some a s strict h1 h2 h3 (pseam_none_sign _ s hs hsm)
    refine ⟨[⟨s, b⟩], ?_, pcov_one s hs _⟩
    simp [betweenSeams, traverse, hb]
  · obtain ⟨hlv, hvu, hv0⟩ := pseam_some_val _ s hsm
    obtain ⟨b1, hb1⟩ := pdecision_some a ⟨s.lower, v⟩ strict h1 h2 h3 (by
      simp only [hv0]
      rcases le_total 0 (a.constant.atQ s.lower) with h | h
      · exact Or.inl ⟨h, le_rfl⟩
      · exact Or.inr ⟨h, le_rfl⟩)
    obtain ⟨b2, hb2⟩ := pdecision_some a ⟨v, s.upper⟩ strict h1 h2 h3 (by
      simp only [hv0]
      rcases le_total 0 (a.constant.atQ s.upper) with h | h
      · exact Or.inl ⟨le_rfl, h⟩
      · exact Or.inr ⟨le_rfl, h⟩)
    refine ⟨[⟨⟨s.lower, v⟩, b1⟩, ⟨⟨v, s.upper⟩, b2⟩], ?_, ?_⟩
    · simp [betweenSeams, traverse, insertSeam, hvu, hb1, hb2]
    · simp [checkCover, hlv, hvu]


/-! ## Floor series are covers -/

def asc : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, j => j :: asc n (j+1)

def dsc : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, k => k :: dsc n (k-1)

theorem range_map_asc (n : ℕ) : ∀ lo : ℤ,
    (List.range n).map (fun i : ℕ => lo + (i : ℤ)) = asc n lo := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, asc, ← ih (lo+1)]
    congr 1
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      push_cast
      ring

theorem indices_eq_asc (lo hi : ℤ) : GExpr.indices lo hi = asc (hi + 1 - lo).toNat lo := by
  unfold GExpr.indices
  exact range_map_asc _ lo

theorem asc_snoc (n : ℕ) : ∀ j : ℤ, asc (n+1) j = asc n j ++ [j + n] := by
  induction n with
  | zero => intro j; simp [asc]
  | succ n ih =>
    intro j
    rw [asc, ih (j+1), asc]
    simp only [List.cons_append]
    congr 2
    push_cast; ring

theorem asc_reverse (n : ℕ) : ∀ lo : ℤ, (asc n lo).reverse = dsc n (lo + n - 1) := by
  induction n with
  | zero => intro lo; rfl
  | succ n ih =>
    intro lo
    rw [asc_snoc, List.reverse_append, ih]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, dsc]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring

theorem dsc_eq_map (n : ℕ) : ∀ k : ℤ, dsc n k = (asc n (-k-1)).map (fun j => -j-1) := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [dsc, ih (k-1), asc, List.map_cons]
    have e : -(k-1)-1 = -k := by ring
    have e' : -k-1+1 = -k := by ring
    rw [e, e']
    congr 1
    ring

theorem pchain_cov (l u : ℚ) (hlu : l < u) (p : ℤ → ℚ) (hp : StrictMono p)
    (V : ℤ → Poly) (mk : ℤ → Option (Piece Poly))
    (hmk : ∀ j, mk j = if max l (p j) < min u (p (j+1)) then
      some ⟨⟨max l (p j), min u (p (j+1))⟩, V j⟩ else none) :
    ∀ (n : ℕ) (j0 : ℤ), l < p (j0+1) → p (j0 + n) < u →
      checkCover (min u (p (j0 + n + 1))) (max l (p j0)) ((asc (n+1) j0).filterMap mk) = true ∧
      ∀ q ∈ (asc (n+1) j0).filterMap mk, ∃ j, q.value = V j := by
  intro n
  induction n with
  | zero =>
    intro j0 h1 h2
    simp only [Nat.cast_zero, add_zero] at h2 ⊢
    have hj : p j0 < p (j0+1) := hp (by omega)
    have hne : max l (p j0) < min u (p (j0+1)) :=
      max_lt (lt_min hlu h1) (lt_min h2 hj)
    simp [asc, hmk, hne, checkCover]
  | succ n ih =>
    intro j0 h1 h2
    have hj : p j0 < p (j0+1) := hp (by omega)
    have hu1 : p (j0+1) < u := lt_of_le_of_lt (hp.monotone (by omega)) h2
    have hne : max l (p j0) < min u (p (j0+1)) :=
      max_lt (lt_min hlu h1) (lt_min (hj.trans hu1) hj)
    have e : j0 + 1 + (n : ℤ) = j0 + ((n+1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : j0 + ((n+1 : ℕ) : ℤ) + 1 = j0 + 1 + (n : ℤ) + 1 := by push_cast; ring
    obtain ⟨ihc, ihq⟩ := ih (j0+1) (lt_trans h1 (hp (by omega))) (by rw [e]; exact h2)
    have hm1 : min u (p (j0+1)) = p (j0+1) := min_eq_right hu1.le
    have hm2 : max l (p (j0+1)) = p (j0+1) := max_eq_right h1.le
    rw [hm2] at ihc
    have hcons : (asc (n+1+1) j0).filterMap mk =
        ⟨⟨max l (p j0), min u (p (j0+1))⟩, V j0⟩ :: (asc (n+1) (j0+1)).filterMap mk := by
      rw [asc, List.filterMap_cons, hmk j0, if_pos hne]
    rw [hcons]
    refine ⟨?_, ?_⟩
    · rw [e2]
      simp only [checkCover, hm1, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by simp, by rwa [hm1] at hne⟩, ihc⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨j0, rfl⟩
      · exact ihq q hq

theorem pfloorSeries_cov (s : Span) (hs : s.lower < s.upper) (a b : ℚ) (d : ℤ) :
    checkCover s.upper s.lower (floorSeries s a b d) = true ∧
    ∀ q ∈ floorSeries s a b d, ∃ k : ℤ, q.value = ⟨(k : ℚ), (d : ℚ), 0⟩ := by
  unfold floorSeries
  by_cases hb0 : b = 0
  · simp only [hb0, if_true]
    refine ⟨pcov_one s hs _, ?_⟩
    intro q hq
    simp only [onePiece, List.mem_singleton] at hq
    subst hq
    exact ⟨⌊a⌋, rfl⟩
  · simp only [hb0, if_false]
    rcases lt_or_gt_of_ne hb0 with hneg | hpos
    · -- negative slope: the list is traversed downwards
      have hxy : a + b * s.upper < a + b * s.lower := by nlinarith
      rw [min_eq_right hxy.le, max_eq_left hxy.le, if_neg (not_lt.mpr hneg.le)]
      have hlh : ⌊a + b * s.upper⌋ ≤ ⌈a + b * s.lower⌉ - 1 := by
        have h1 := Int.floor_le (a + b * s.upper)
        have h2 := Int.le_ceil (a + b * s.lower)
        have h3 : (⌊a + b * s.upper⌋ : ℚ) < (⌈a + b * s.lower⌉ : ℚ) := by linarith
        have h4 : ⌊a + b * s.upper⌋ < ⌈a + b * s.lower⌉ := by exact_mod_cast h3
        omega
      generalize hlo : ⌊a + b * s.upper⌋ = lo at hlh
      generalize hhi : ⌈a + b * s.lower⌉ - 1 = hi at hlh
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (hi + 1 - lo).toNat = m + 1 := ⟨(hi - lo).toNat, by omega⟩
      have hmn : (m : ℤ) = hi - lo := by omega
      rw [indices_eq_asc, hm, asc_reverse, dsc_eq_map]
      have e1 : lo + ((m + 1 : ℕ) : ℤ) - 1 = hi := by push_cast; omega
      rw [e1, List.filterMap_map]
      let p : ℤ → ℚ := fun j => (-(j : ℚ) - a) / b
      have hp : StrictMono p := by
        intro i j hij
        have : (i : ℚ) < j := by exact_mod_cast hij
        have e : p j - p i = ((i : ℚ) - j) / b := by simp only [p]; ring
        have : 0 < ((i : ℚ) - j) / b := div_pos_of_neg_of_neg (by linarith) hneg
        linarith
      have hmk : ∀ j : ℤ, (floorPiece s a b d ∘ fun j : ℤ => -j - 1) j =
          if max s.lower (p j) < min s.upper (p (j+1)) then
            some ⟨⟨max s.lower (p j), min s.upper (p (j+1))⟩,
              (fun j : ℤ => (⟨((-j - 1 : ℤ) : ℚ), (d : ℚ), 0⟩ : Poly)) j⟩ else none := by
        intro j
        have hlt : p j < p (j+1) := hp (by omega)
        simp only [Function.comp, floorPiece, p] at hlt ⊢
        push_cast at hlt ⊢
        have e1 : ((-(j : ℚ) - 1 - a) / b) = (-((j : ℚ) + 1) - a) / b := by ring_nf
        have e2 : ((-(j : ℚ) - 1 + 1 - a) / b) = (-(j : ℚ) - a) / b := by ring_nf
        rw [e1, e2]
        rw [min_eq_right hlt.le, max_eq_left hlt.le]
      have := pchain_cov s.lower s.upper hs p hp
        (fun j : ℤ => (⟨((-j - 1 : ℤ) : ℚ), (d : ℚ), 0⟩ : Poly))
        (floorPiece s a b d ∘ fun j : ℤ => -j - 1) hmk m (-hi - 1) ?_ ?_
      · obtain ⟨hc, hq⟩ := this
        have f1 : max s.lower (p (-hi - 1)) = s.lower := by
          apply max_eq_left
          simp only [p]
          push_cast
          rw [div_le_iff_of_neg hneg]
          have := Int.le_ceil (a + b * s.lower)
          have h5 : (hi : ℚ) = (⌈a + b * s.lower⌉ : ℚ) - 1 := by rw [← hhi]; push_cast; ring
          nlinarith
        have f2 : min s.upper (p (-hi - 1 + (m : ℤ) + 1)) = s.upper := by
          apply min_eq_left
          simp only [p]
          have e : -hi - 1 + (m : ℤ) + 1 = -lo := by omega
          rw [e]
          push_cast
          rw [le_div_iff_of_neg hneg]
          have := Int.floor_le (a + b * s.upper)
          have h5 : (lo : ℚ) = (⌊a + b * s.upper⌋ : ℚ) := by rw [← hlo]
          nlinarith
        rw [f1, f2] at hc
        refine ⟨hc, ?_⟩
        intro q hq'
        obtain ⟨j, hj⟩ := hq q hq'
        exact ⟨-j - 1, by rw [hj]⟩
      · simp only [p]
        push_cast
        rw [lt_div_iff_of_neg hneg]
        have := Int.ceil_lt_add_one (a + b * s.lower)
        have h5 : (hi : ℚ) = (⌈a + b * s.lower⌉ : ℚ) - 1 := by rw [← hhi]; push_cast; ring
        nlinarith
      · simp only [p]
        have e : -hi - 1 + (m : ℤ) = -lo - 1 := by omega
        rw [e]
        push_cast
        rw [div_lt_iff_of_neg hneg]
        have := Int.lt_floor_add_one (a + b * s.upper)
        have h5 : (lo : ℚ) = (⌊a + b * s.upper⌋ : ℚ) := by rw [← hlo]
        nlinarith
    · -- positive slope
      have hxy : a + b * s.lower < a + b * s.upper := by nlinarith
      rw [min_eq_left hxy.le, max_eq_right hxy.le, if_pos hpos]
      have hlh : ⌊a + b * s.lower⌋ ≤ ⌈a + b * s.upper⌉ - 1 := by
        have h1 := Int.floor_le (a + b * s.lower)
        have h2 := Int.le_ceil (a + b * s.upper)
        have h3 : (⌊a + b * s.lower⌋ : ℚ) < (⌈a + b * s.upper⌉ : ℚ) := by linarith
        have h4 : ⌊a + b * s.lower⌋ < ⌈a + b * s.upper⌉ := by exact_mod_cast h3
        omega
      generalize hlo : ⌊a + b * s.lower⌋ = lo at hlh
      generalize hhi : ⌈a + b * s.upper⌉ - 1 = hi at hlh
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (hi + 1 - lo).toNat = m + 1 := ⟨(hi - lo).toNat, by omega⟩
      rw [indices_eq_asc, hm]
      have hlm : lo + (m : ℤ) = hi := by omega
      let p : ℤ → ℚ := fun j => ((j : ℚ) - a) / b
      have hp : StrictMono p := by
        intro i j hij
        have : (i : ℚ) < j := by exact_mod_cast hij
        have e : p j - p i = ((j : ℚ) - i) / b := by simp only [p]; ring
        have : 0 < ((j : ℚ) - i) / b := div_pos (by linarith) hpos
        linarith
      have hmk : ∀ j : ℤ, floorPiece s a b d j =
          if max s.lower (p j) < min s.upper (p (j+1)) then
            some ⟨⟨max s.lower (p j), min s.upper (p (j+1))⟩,
              (fun j : ℤ => (⟨(j : ℚ), (d : ℚ), 0⟩ : Poly)) j⟩ else none := by
        intro j
        have hlt : p j < p (j+1) := hp (by omega)
        simp only [floorPiece, p] at hlt ⊢
        push_cast at hlt ⊢
        rw [min_eq_left hlt.le, max_eq_right hlt.le]
      have := pchain_cov s.lower s.upper hs p hp
        (fun j : ℤ => (⟨(j : ℚ), (d : ℚ), 0⟩ : Poly)) (floorPiece s a b d) hmk m lo ?_ ?_
      · obtain ⟨hc, hq⟩ := this
        have f1 : max s.lower (p lo) = s.lower := by
          apply max_eq_left
          simp only [p]
          rw [div_le_iff₀ hpos]
          have := Int.floor_le (a + b * s.lower)
          have h5 : (lo : ℚ) = (⌊a + b * s.lower⌋ : ℚ) := by rw [← hlo]
          nlinarith
        have f2 : min s.upper (p (lo + (m : ℤ) + 1)) = s.upper := by
          apply min_eq_left
          simp only [p]
          rw [hlm]
          push_cast
          rw [le_div_iff₀ hpos]
          have := Int.le_ceil (a + b * s.upper)
          have h5 : (hi : ℚ) = (⌈a + b * s.upper⌉ : ℚ) - 1 := by rw [← hhi]; push_cast; ring
          nlinarith
        rw [f1, f2] at hc
        refine ⟨hc, ?_⟩
        intro q hq'
        obtain ⟨j, hj⟩ := hq q hq'
        exact ⟨j, by rw [hj]⟩
      · simp only [p]
        push_cast
        rw [lt_div_iff₀ hpos]
        have := Int.lt_floor_add_one (a + b * s.lower)
        have h5 : (lo : ℚ) = (⌊a + b * s.lower⌋ : ℚ) := by rw [← hlo]
        nlinarith
      · simp only [p]
        rw [hlm, div_lt_iff₀ hpos]
        have := Int.ceil_lt_add_one (a + b * s.upper)
        have h5 : (hi : ℚ) = (⌈a + b * s.upper⌉ : ℚ) - 1 := by rw [← hhi]; push_cast; ring
        nlinarith


end TailCompiler
end CatalanCore.Uniform.Content.Generic.UR
