module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailBase

/-! # Integer evaluator, IE7b: phase signs and scores

The plain `PhaseSigns.decisions` decides, over an open span, the sign of four affine rows in the
phase.  The integer form keeps each row `intercept + slope * t` as an integer pair at one positive
scale `sc`: only signs of values and the seam `-intercept / slope` are ever read, so the scale drops
out (`PA.val` is `sc * t.den` times the plain value).  A score is a pair of polynomials at the tail
denominator `D`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

/-! ### Phase affines -/

/-- `intercept + slope * t`, at an implicit positive scale. -/
structure PA where
  i : ℤ
  s : ℤ

/-- The sign data of the value at `t`: `sc * t.den` times the plain value. -/
def PA.val (a : PA) (t : Pt) : ℤ := a.i * (t.den : ℤ) + a.s * t.num

def PA.seam (s : ISpan) (a : PA) : Option Pt :=
  if a.s = 0 then none else
    let v : Pt := if 0 < a.s then ⟨-a.i, a.s.toNat⟩ else ⟨a.i, (-a.s).toNat⟩
    if s.lo.lt v && v.lt s.hi then some v else none

def PA.nonnegOver (a : PA) (s : ISpan) : Bool := decide (0 ≤ a.val s.lo ∧ 0 ≤ a.val s.hi)
def PA.nonposOver (a : PA) (s : ISpan) : Bool := decide (a.val s.lo ≤ 0 ∧ a.val s.hi ≤ 0)
def PA.posInside (a : PA) (s : ISpan) : Bool :=
  a.nonnegOver s && decide (0 < a.val s.lo ∨ 0 < a.val s.hi)
def PA.negInside (a : PA) (s : ISpan) : Bool :=
  a.nonposOver s && decide (a.val s.lo < 0 ∨ a.val s.hi < 0)

structure PS where
  constant : PA
  linear : PA
  quadratic : PA
  cubic : PA

def PS.rows (a : PS) : List PA := [a.constant, a.linear, a.quadratic, a.cubic]

def PS.decision (a : PS) (s : ISpan) (strict : Bool) : Option Bool :=
  if a.rows.all (fun b => b.nonnegOver s) && (!strict || a.constant.posInside s) then some true
  else if a.rows.all (fun b => b.nonposOver s) && (strict || a.constant.negInside s) then some false
  else none

def insertSeam (x : Pt) : List Pt → List Pt
  | [] => [x]
  | y :: ys => if x.lt y then x :: y :: ys else if x.eq y then y :: ys else y :: insertSeam x ys

def betweenSeams : List Pt → List ISpan
  | l :: r :: rest => ⟨l, r⟩ :: betweenSeams (r :: rest)
  | _ => []

def PS.decisions (a : PS) (s : ISpan) (strict : Bool) : Option (ISer Bool) :=
  let roots := a.rows.filterMap (PA.seam s)
  let bounds := s.lo :: roots.foldr insertSeam [s.hi]
  TailCompiler.traverse (fun w => (a.decision w strict).map (fun b => ⟨w, b⟩)) (betweenSeams bounds)

/-! ### Scores -/

structure Sc where
  a : IP
  b : IP

def Sc.zero : Sc := ⟨IP.zero, IP.zero⟩
def Sc.add (x y : Sc) : Sc := ⟨x.a.add y.a, x.b.add y.b⟩
def Sc.sub (x y : Sc) : Sc := ⟨x.a.sub y.a, x.b.sub y.b⟩

def Sc.indexScale (c : IP) (x : Sc) : Option Sc := do
  pure ⟨← c.mul x.a, ← c.mul x.b⟩

/-- Exact scaling by a rational: `none` unless the integer divisions are exact. -/
def IP.scaleQ (c : ℚ) (a : IP) : Option IP :=
  if (a.c * c.num) % (c.den : ℤ) = 0 ∧ (a.l * c.num) % (c.den : ℤ) = 0 ∧
      (a.q * c.num) % (c.den : ℤ) = 0 then
    some ⟨(a.c * c.num) / (c.den : ℤ), (a.l * c.num) / (c.den : ℤ), (a.q * c.num) / (c.den : ℤ)⟩
  else none

def Sc.scaleQ (c : ℚ) (x : Sc) : Option Sc := do
  let a ← x.a.scaleQ c
  let b ← x.b.scaleQ c
  pure ⟨a, b⟩

def Sc.signs (P : ℤ) (x : Sc) : PS :=
  ⟨⟨x.b.c, x.a.c⟩, ⟨x.b.l + P * x.a.c, x.a.l⟩, ⟨x.b.q + P * x.a.l, x.a.q⟩, ⟨P * x.a.q, 0⟩⟩

def polySigns (a : IP) : PS := ⟨⟨a.c, 0⟩, ⟨a.l, 0⟩, ⟨a.q, 0⟩, ⟨0, 0⟩⟩

def Sc.toScore (D : ℕ) (x : Sc) : TailCompiler.Score := ⟨x.a.toPoly D, x.b.toPoly D⟩

/-! ### Correspondence -/

def PA.toAff (sc : ℕ) (a : PA) : TailCompiler.PhaseAffine := ⟨(a.i : ℚ) / sc, (a.s : ℚ) / sc⟩

def PS.toSigns (sc : ℕ) (a : PS) : TailCompiler.PhaseSigns :=
  ⟨a.constant.toAff sc, a.linear.toAff sc, a.quadratic.toAff sc, a.cubic.toAff sc⟩

section lemmas

variable {sc : ℕ}

theorem atQ_eq (hsc : 0 < sc) (a : PA) {t : Pt} (ht : t.Ok) :
    (a.toAff sc).atQ t.toRat = (a.val t : ℚ) / ((sc : ℚ) * t.den) := by
  have h1 : (sc : ℚ) ≠ 0 := by exact_mod_cast hsc.ne'
  have h2 : (t.den : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [TailCompiler.PhaseAffine.atQ, PA.toAff, Pt.toRat, PA.val]
  push_cast
  field_simp

private theorem pos_den (hsc : 0 < sc) {t : Pt} (ht : t.Ok) : (0 : ℚ) < (sc : ℚ) * t.den := by
  have h1 : (0 : ℚ) < sc := by exact_mod_cast hsc
  have h2 : (0 : ℚ) < t.den := by exact_mod_cast ht
  positivity

theorem zero_le_atQ (hsc : 0 < sc) (a : PA) {t : Pt} (ht : t.Ok) :
    0 ≤ (a.toAff sc).atQ t.toRat ↔ 0 ≤ a.val t := by
  rw [atQ_eq hsc a ht, le_div_iff₀ (pos_den hsc ht)]
  simp

theorem atQ_le_zero (hsc : 0 < sc) (a : PA) {t : Pt} (ht : t.Ok) :
    (a.toAff sc).atQ t.toRat ≤ 0 ↔ a.val t ≤ 0 := by
  rw [atQ_eq hsc a ht, div_le_iff₀ (pos_den hsc ht)]
  simp

theorem zero_lt_atQ (hsc : 0 < sc) (a : PA) {t : Pt} (ht : t.Ok) :
    0 < (a.toAff sc).atQ t.toRat ↔ 0 < a.val t := by
  rw [atQ_eq hsc a ht, lt_div_iff₀ (pos_den hsc ht)]
  simp

theorem atQ_lt_zero (hsc : 0 < sc) (a : PA) {t : Pt} (ht : t.Ok) :
    (a.toAff sc).atQ t.toRat < 0 ↔ a.val t < 0 := by
  rw [atQ_eq hsc a ht, div_lt_iff₀ (pos_den hsc ht)]
  simp

theorem nonnegOver_eq (hsc : 0 < sc) (a : PA) {s : ISpan} (hs : s.Ok) :
    (a.toAff sc).nonnegOver s.toSpan = a.nonnegOver s := by
  unfold TailCompiler.PhaseAffine.nonnegOver PA.nonnegOver ISpan.toSpan
  apply decide_eq_decide.mpr
  rw [zero_le_atQ hsc a hs.1, zero_le_atQ hsc a hs.2]

theorem nonposOver_eq (hsc : 0 < sc) (a : PA) {s : ISpan} (hs : s.Ok) :
    (a.toAff sc).nonposOver s.toSpan = a.nonposOver s := by
  unfold TailCompiler.PhaseAffine.nonposOver PA.nonposOver ISpan.toSpan
  apply decide_eq_decide.mpr
  rw [atQ_le_zero hsc a hs.1, atQ_le_zero hsc a hs.2]

theorem posInside_eq (hsc : 0 < sc) (a : PA) {s : ISpan} (hs : s.Ok) :
    (a.toAff sc).posInside s.toSpan = a.posInside s := by
  unfold TailCompiler.PhaseAffine.posInside PA.posInside
  rw [nonnegOver_eq hsc a hs]
  congr 1
  apply decide_eq_decide.mpr
  unfold ISpan.toSpan
  rw [zero_lt_atQ hsc a hs.1, zero_lt_atQ hsc a hs.2]

theorem negInside_eq (hsc : 0 < sc) (a : PA) {s : ISpan} (hs : s.Ok) :
    (a.toAff sc).negInside s.toSpan = a.negInside s := by
  unfold TailCompiler.PhaseAffine.negInside PA.negInside
  rw [nonposOver_eq hsc a hs]
  congr 1
  apply decide_eq_decide.mpr
  unfold ISpan.toSpan
  rw [atQ_lt_zero hsc a hs.1, atQ_lt_zero hsc a hs.2]

theorem seam_eq (hsc : 0 < sc) (a : PA) {s : ISpan} (hs : s.Ok) :
    (a.toAff sc).seam s.toSpan = (a.seam s).map Pt.toRat ∧
    ∀ v, a.seam s = some v → v.Ok := by
  have h1 : (sc : ℚ) ≠ 0 := by exact_mod_cast hsc.ne'
  by_cases h0 : a.s = 0
  · have h0' : (a.toAff sc).slope = 0 := by simp [PA.toAff, h0]
    refine ⟨?_, ?_⟩
    · simp [TailCompiler.PhaseAffine.seam, h0', PA.seam, h0]
    · intro v hv; simp [PA.seam, h0] at hv
  · have h0' : (a.toAff sc).slope ≠ 0 := by
      simp only [PA.toAff]
      exact div_ne_zero (by exact_mod_cast h0) h1
    have hsne : (a.s : ℚ) ≠ 0 := by exact_mod_cast h0
    -- the candidate point
    have hcand : ∃ v : Pt, v.Ok ∧ v.toRat = -(a.toAff sc).intercept / (a.toAff sc).slope ∧
        (if 0 < a.s then (⟨-a.i, a.s.toNat⟩ : Pt) else ⟨a.i, (-a.s).toNat⟩) = v := by
      by_cases hp : 0 < a.s
      · refine ⟨⟨-a.i, a.s.toNat⟩, ?_, ?_, by simp [hp]⟩
        · show 0 < a.s.toNat; omega
        · have : ((a.s.toNat : ℕ) : ℚ) = (a.s : ℚ) := by
            have := Int.toNat_of_nonneg hp.le
            exact_mod_cast this
          simp only [Pt.toRat, PA.toAff, this]
          push_cast
          field_simp
      · have hn : a.s < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
        refine ⟨⟨a.i, (-a.s).toNat⟩, ?_, ?_, by simp [hp]⟩
        · show 0 < (-a.s).toNat; omega
        · have : (((-a.s).toNat : ℕ) : ℚ) = -(a.s : ℚ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ -a.s)
            have h2 : (((-a.s).toNat : ℕ) : ℤ) = -a.s := this
            have h3 : ((((-a.s).toNat : ℕ) : ℤ) : ℚ) = ((-a.s : ℤ) : ℚ) := by rw [h2]
            push_cast at h3
            exact_mod_cast h3
          simp only [Pt.toRat, PA.toAff, this]
          field_simp
    obtain ⟨v, hvok, hvq, hvdef⟩ := hcand
    have hlt : ((s.lo.lt v && v.lt s.hi) = true) ↔
        (s.toSpan.lower < v.toRat ∧ v.toRat < s.toSpan.upper) := by
      rw [Bool.and_eq_true, Pt.lt_iff hs.1 hvok, Pt.lt_iff hvok hs.2]
      rfl
    unfold TailCompiler.PhaseAffine.seam PA.seam
    simp only [h0, h0', ↓reduceIte, hvdef, ← hvq]
    by_cases hc : (s.lo.lt v && v.lt s.hi) = true
    · have hc' := hlt.mp hc
      simp only [hc, hc', and_self, ↓reduceIte, Option.map_some]
      refine ⟨trivial, ?_⟩
      intro w hw
      have := Option.some.inj hw
      subst this; exact hvok
    · have hc' : ¬ (s.toSpan.lower < v.toRat ∧ v.toRat < s.toSpan.upper) :=
        fun h => hc (hlt.mpr h)
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte, Option.map_none]
      refine ⟨trivial, ?_⟩
      intro w hw; simp at hw

/-! #### Seams and decisions -/

theorem insertSeam_toRat (x : Pt) (hx : x.Ok) :
    ∀ (l : List Pt), (∀ p ∈ l, p.Ok) →
      ((insertSeam x l).map Pt.toRat = TailCompiler.insertSeam x.toRat (l.map Pt.toRat)) ∧
      (∀ p ∈ insertSeam x l, p.Ok)
  | [], _ => by
    simp only [insertSeam, TailCompiler.insertSeam, List.map_cons, List.map_nil]
    exact ⟨trivial, fun p hp => by simp at hp; subst hp; exact hx⟩
  | y :: ys, hl => by
    have hy : y.Ok := hl y List.mem_cons_self
    have hys : ∀ p ∈ ys, p.Ok := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have ih := insertSeam_toRat x hx ys hys
    simp only [insertSeam, TailCompiler.insertSeam, List.map_cons]
    by_cases h1 : x.lt y = true
    · have h1' : x.toRat < y.toRat := (Pt.lt_iff hx hy).mp h1
      rw [ite_t h1']
      simp only [h1, ↓reduceIte, List.map_cons]
      refine ⟨trivial, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hx
      · exact hl p hp
    · have h1' : ¬ x.toRat < y.toRat := fun h => h1 ((Pt.lt_iff hx hy).mpr h)
      by_cases h2 : x.eq y = true
      · have h2' : x.toRat = y.toRat := (Pt.eq_iff hx hy).mp h2
        rw [ite_f h1', ite_t h2']
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        refine ⟨trivial, ?_⟩
        intro p hp
        exact hl p hp
      · have h2' : ¬ x.toRat = y.toRat := fun h => h2 ((Pt.eq_iff hx hy).mpr h)
        rw [ite_f h1', ite_f h2']
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        refine ⟨by rw [ih.1], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hy
        · exact ih.2 p hp

theorem betweenSeams_spec :
    ∀ (l : List Pt), (∀ p ∈ l, p.Ok) →
      ((betweenSeams l).map ISpan.toSpan = TailCompiler.betweenSeams (l.map Pt.toRat)) ∧
      (∀ w ∈ betweenSeams l, w.Ok)
  | [], _ => by simp [betweenSeams, TailCompiler.betweenSeams]
  | [x], _ => by simp [betweenSeams, TailCompiler.betweenSeams]
  | l :: r :: rest, h => by
    have hl : l.Ok := h l List.mem_cons_self
    have hr : r.Ok := h r (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ p ∈ r :: rest, p.Ok := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := betweenSeams_spec (r :: rest) hrest
    simp only [betweenSeams, TailCompiler.betweenSeams, List.map_cons] at ih ⊢
    refine ⟨?_, ?_⟩
    · rw [ih.1]; rfl
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨hl, hr⟩
      · exact ih.2 w hw

theorem decision_eq (hsc : 0 < sc) (a : PS) {s : ISpan} (hs : s.Ok) (strict : Bool) :
    (a.toSigns sc).decision s.toSpan strict = a.decision s strict := by
  unfold TailCompiler.PhaseSigns.decision PS.decision
  have hr : (a.toSigns sc).rows = a.rows.map (PA.toAff sc) := rfl
  have hc : (a.toSigns sc).constant = a.constant.toAff sc := rfl
  rw [hr, hc]
  simp only [List.all_map, Function.comp_def, nonnegOver_eq hsc _ hs, nonposOver_eq hsc _ hs,
    posInside_eq hsc _ hs, negInside_eq hsc _ hs]

theorem filterMap_seam (hsc : 0 < sc) {s : ISpan} (hs : s.Ok) :
    ∀ L : List PA,
      ((L.filterMap (PA.seam s)).map Pt.toRat =
        (L.map (PA.toAff sc)).filterMap (TailCompiler.PhaseAffine.seam s.toSpan)) ∧
      (∀ p ∈ L.filterMap (PA.seam s), p.Ok)
  | [] => by simp
  | a :: L => by
    have ih := filterMap_seam hsc hs L
    obtain ⟨he, hok⟩ := seam_eq hsc a hs
    cases hv : a.seam s with
    | none =>
      rw [hv] at he
      simp only [List.map_cons, List.filterMap_cons, he, hv, Option.map_none]
      exact ih
    | some v =>
      rw [hv] at he
      simp only [Option.map_some] at he
      simp only [List.map_cons, List.filterMap_cons, he, hv]
      refine ⟨by rw [ih.1], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hok p hv
      · exact ih.2 p hp

theorem foldr_insertSeam (e : Pt) (he : e.Ok) :
    ∀ L : List Pt, (∀ p ∈ L, p.Ok) →
      ((L.foldr insertSeam [e]).map Pt.toRat =
        (L.map Pt.toRat).foldr TailCompiler.insertSeam [e.toRat]) ∧
      (∀ p ∈ L.foldr insertSeam [e], p.Ok)
  | [], _ => by
    simp only [List.foldr_nil, List.map_cons, List.map_nil]
    exact ⟨trivial, fun p hp => by simp at hp; subst hp; exact he⟩
  | x :: L, h => by
    have hx : x.Ok := h x List.mem_cons_self
    have hL : ∀ p ∈ L, p.Ok := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := foldr_insertSeam e he L hL
    have hi := insertSeam_toRat x hx _ ih.2
    simp only [List.foldr_cons, List.map_cons]
    exact ⟨by rw [hi.1, ih.1], hi.2⟩

theorem decisions_ser (hsc : 0 < sc) (a : PS) {s : ISpan} (hs : s.Ok) (strict : Bool)
    (r : ISer Bool) (h : a.decisions s strict = some r) :
    SerOk r ∧ (a.toSigns sc).decisions s.toSpan strict = some (ser id r) := by
  unfold PS.decisions at h
  obtain ⟨hfm1, hfm2⟩ := filterMap_seam hsc hs a.rows
  obtain ⟨hf1, hf2⟩ := foldr_insertSeam s.hi hs.2 _ hfm2
  have hbok : ∀ p ∈ s.lo :: (List.filterMap (PA.seam s) a.rows).foldr insertSeam [s.hi], p.Ok := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hs.1
    · exact hf2 p hp
  obtain ⟨hb1, hb2⟩ := betweenSeams_spec _ hbok
  have hmap : ((s.lo :: (List.filterMap (PA.seam s) a.rows).foldr insertSeam [s.hi]).map Pt.toRat) =
      s.toSpan.lower :: ((List.map (PA.toAff sc) a.rows).filterMap
        (TailCompiler.PhaseAffine.seam s.toSpan)).foldr TailCompiler.insertSeam [s.toSpan.upper] := by
    simp only [List.map_cons]
    rw [hf1, hfm1]
    rfl
  have hg : ∀ w ∈ betweenSeams (s.lo :: (List.filterMap (PA.seam s) a.rows).foldr insertSeam [s.hi]),
      ∀ y, (fun w => (a.decision w strict).map (fun b => (⟨w, b⟩ : IPc Bool))) w = some y →
        (fun w' => ((a.toSigns sc).decision w' strict).map
          (fun b => (⟨w', b⟩ : TailCompiler.Piece Bool))) w.toSpan = some (IPc.toPiece id y) := by
    intro w hw y hy
    have hwo : w.Ok := hb2 w hw
    simp only [Option.map_eq_some_iff] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    dsimp only
    rw [decision_eq hsc a hwo strict, hb]
    rfl
  refine ⟨?_, ?_⟩
  · refine traverse_mem _ (fun y : IPc Bool => y.span.Ok) _ r ?_ h
    intro w hw y hy
    have hwo : w.Ok := hb2 w hw
    simp only [Option.map_eq_some_iff] at hy
    obtain ⟨b, _, rfl⟩ := hy
    exact hwo
  · have key := traverse_ser _ (fun w' => ((a.toSigns sc).decision w' strict).map
        (fun b => (⟨w', b⟩ : TailCompiler.Piece Bool))) ISpan.toSpan (IPc.toPiece id) _ r hg h
    unfold TailCompiler.PhaseSigns.decisions
    have hr : (a.toSigns sc).rows = a.rows.map (PA.toAff sc) := rfl
    rw [hr]
    simp only [← hmap, hb1] at key ⊢
    exact key

end lemmas

section score

variable {D : ℕ}

theorem Sc.toScore_add (x y : Sc) : (x.add y).toScore D = (x.toScore D).add (y.toScore D) := by
  simp only [Sc.toScore, Sc.add, TailCompiler.Score.add, IP.toPoly_add]

theorem Sc.toScore_sub (x y : Sc) : (x.sub y).toScore D = (x.toScore D).sub (y.toScore D) := by
  simp only [Sc.toScore, Sc.sub, TailCompiler.Score.sub, TailCompiler.Score.add,
    TailCompiler.Score.scale, IP.toPoly_sub, TailCompiler.Poly.sub]

theorem Sc.toScore_zero : Sc.zero.toScore D = TailCompiler.Score.zero := by
  simp [Sc.toScore, Sc.zero, IP.zero, TailCompiler.Score.zero, TailCompiler.Poly.zero, IP.toPoly_eq]

theorem Sc.signs_eq (hD : 0 < D) (P : ℕ) (x : Sc) :
    (x.signs (P : ℤ)).toSigns D = TailCompiler.Score.signs (P : ℚ) (x.toScore D) := by
  have h : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [Sc.signs, PS.toSigns, PA.toAff, TailCompiler.Score.signs, Sc.toScore, IP.toPoly_eq]
  push_cast
  congr 1 <;> congr 1 <;> first | (field_simp; done) | (field_simp; ring)

theorem polySigns_eq (hD : 0 < D) (a : IP) :
    (polySigns a).toSigns D = TailCompiler.polySigns (a.toPoly D) := by
  have h : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp [polySigns, PS.toSigns, PA.toAff, TailCompiler.polySigns, IP.toPoly_eq]

theorem Sc.indexScale_eq (hD : 0 < D) {c : IP} {x r : Sc} (h : Sc.indexScale c x = some r) :
    TailCompiler.Score.indexScale (c.toPoly 1) (x.toScore D) = some (r.toScore D) := by
  unfold Sc.indexScale at h
  cases h1 : c.mul x.a with
  | none => simp [h1, bind, Option.bind] at h
  | some a =>
    cases h2 : c.mul x.b with
    | none => simp [h1, h2, bind, Option.bind] at h
    | some b =>
      simp only [h1, h2, bind, Option.bind, pure] at h
      have hr := Option.some.inj h
      subst hr
      have e1 := IP.toPoly_mul Nat.one_pos hD h1
      have e2 := IP.toPoly_mul Nat.one_pos hD h2
      simp only [Nat.one_mul] at e1 e2
      simp only [TailCompiler.Score.indexScale, Sc.toScore, e1, e2, bind, Option.bind, pure]

theorem IP.scaleQ_eq (hD : 0 < D) {c : ℚ} {a r : IP} (h : a.scaleQ c = some r) :
    r.toPoly D = (a.toPoly D).scale c := by
  unfold IP.scaleQ at h
  split at h
  · rename_i hm
    have hr := Option.some.inj h
    subst hr
    have hden : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
    have hden' : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have ex : ∀ z : ℤ, (z * c.num) % (c.den : ℤ) = 0 →
        ((((z * c.num) / (c.den : ℤ) : ℤ)) : ℚ) = (z : ℚ) * c := by
      intro z hz
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hz)
      have h2 : ((((z * c.num) / (c.den : ℤ) : ℤ) * (c.den : ℤ) : ℤ) : ℚ) = ((z * c.num : ℤ) : ℚ) := by
        rw [this]
      push_cast at h2
      have hc : c = (c.num : ℚ) / c.den := (Rat.num_div_den _).symm
      conv_rhs => rw [hc]
      field_simp
      linarith
    simp only [IP.toPoly_eq, TailCompiler.Poly.scale]
    rw [ex _ hm.1, ex _ hm.2.1, ex _ hm.2.2]
    congr 1 <;> field_simp
  · simp at h

theorem Sc.scaleQ_eq (hD : 0 < D) {c : ℚ} {x r : Sc} (h : x.scaleQ c = some r) :
    r.toScore D = (x.toScore D).scale c := by
  unfold Sc.scaleQ at h
  cases h1 : x.a.scaleQ c with
  | none => simp [h1, bind, Option.bind] at h
  | some a =>
    cases h2 : x.b.scaleQ c with
    | none => simp [h1, h2, bind, Option.bind] at h
    | some b =>
      simp only [h1, h2, bind, Option.bind, pure] at h
      have hr := Option.some.inj h
      subst hr
      simp only [Sc.toScore, TailCompiler.Score.scale, IP.scaleQ_eq hD h1, IP.scaleQ_eq hD h2]

end score

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
