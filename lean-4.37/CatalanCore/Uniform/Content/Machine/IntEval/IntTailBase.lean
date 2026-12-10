module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntPoint
public import CatalanCore.Uniform.Content.Machine.TailEmit

/-! # Integer evaluator, IE7: the tail's series algebra on integer points

The plain tail compiler (`TailCompiler`, TailEmit.lean) works on open spans with rational endpoints
and quadratic polynomials in the period index with rational coefficients.  Here the spans are integer
points (`Pt`, compared by cross multiplication) and a polynomial is an integer triple `IP` at an
implicit positive scale: integer-valued data (the environment, floors, indices) at scale 1, scores at
the tail denominator `D`.  This module holds the types, the series algebra (`overlay`, `traverse`,
`refinePieces`) and their correspondence with the plain objects.  Nothing here reads a template.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

/-! ### Integer polynomials at an implicit scale -/

structure IP where
  c : ℤ
  l : ℤ
  q : ℤ
  deriving DecidableEq

def IP.zero : IP := ⟨0, 0, 0⟩
def IP.add (a b : IP) : IP := ⟨a.c + b.c, a.l + b.l, a.q + b.q⟩
def IP.neg (a : IP) : IP := ⟨-a.c, -a.l, -a.q⟩
def IP.sub (a b : IP) : IP := ⟨a.c - b.c, a.l - b.l, a.q - b.q⟩

/-- The plain `Poly.mul` condition and product, on integer triples. -/
def IP.mul (a b : IP) : Option IP :=
  if a.l * b.q + a.q * b.l = 0 ∧ a.q * b.q = 0 then
    some ⟨a.c * b.c, a.c * b.l + a.l * b.c, a.c * b.q + a.l * b.l + a.q * b.c⟩
  else none

def IP.readShift (a : IP) : Option (ℤ × ℤ) := if a.q ≠ 0 then none else some (a.c, a.l)

/-- The plain polynomial of an integer triple at scale `D`. -/
def IP.toPoly (D : ℕ) (a : IP) : TailCompiler.Poly :=
  ⟨Rat.divInt a.c D, Rat.divInt a.l D, Rat.divInt a.q D⟩

theorem IP.toPoly_eq (D : ℕ) (a : IP) :
    a.toPoly D = ⟨(a.c : ℚ) / D, (a.l : ℚ) / D, (a.q : ℚ) / D⟩ := by
  simp [IP.toPoly, Rat.divInt_eq_div]

theorem IP.toPoly_add (D : ℕ) (a b : IP) :
    (a.add b).toPoly D = (a.toPoly D).add (b.toPoly D) := by
  simp only [IP.toPoly_eq, IP.add, TailCompiler.Poly.add]
  push_cast
  congr 1 <;> ring

theorem IP.toPoly_neg (D : ℕ) (a : IP) :
    a.neg.toPoly D = (a.toPoly D).scale (-1) := by
  simp only [IP.toPoly_eq, IP.neg, TailCompiler.Poly.scale]
  push_cast
  congr 1 <;> ring

theorem IP.toPoly_sub (D : ℕ) (a b : IP) :
    (a.sub b).toPoly D = (a.toPoly D).sub (b.toPoly D) := by
  simp only [IP.toPoly_eq, IP.sub, TailCompiler.Poly.sub, TailCompiler.Poly.add,
    TailCompiler.Poly.scale]
  push_cast
  congr 1 <;> ring

theorem IP.toPoly_mul {Da Db : ℕ} (ha : 0 < Da) (hb : 0 < Db) {a b r : IP}
    (h : a.mul b = some r) :
    (a.toPoly Da).mul (b.toPoly Db) = some (r.toPoly (Da * Db)) := by
  unfold IP.mul at h
  split at h
  · rename_i hc
    have hr : (⟨a.c * b.c, a.c * b.l + a.l * b.c, a.c * b.q + a.l * b.l + a.q * b.c⟩ : IP) = r :=
      Option.some.inj h
    subst hr
    have hDa : (Da : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hDb : (Db : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have c1 : (a.l : ℚ) * b.q + a.q * b.l = 0 := by exact_mod_cast hc.1
    have c2 : (a.q : ℚ) * b.q = 0 := by exact_mod_cast hc.2
    simp only [TailCompiler.Poly.mul, IP.toPoly_eq]
    have e1 : (a.l : ℚ) / Da * ((b.q : ℚ) / Db) + (a.q : ℚ) / Da * ((b.l : ℚ) / Db) = 0 := by
      field_simp
      linarith
    have e2 : (a.q : ℚ) / Da * ((b.q : ℚ) / Db) = 0 := by
      field_simp
      linarith
    have hcond : (a.l : ℚ) / Da * ((b.q : ℚ) / Db) + (a.q : ℚ) / Da * ((b.l : ℚ) / Db) = 0 ∧
        (a.q : ℚ) / Da * ((b.q : ℚ) / Db) = 0 := ⟨e1, e2⟩
    simp only [hcond, and_self, ↓reduceIte]
    congr 1
    simp only [TailCompiler.Poly.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · simp at h

theorem IP.toPoly_mul_none {Da Db : ℕ} (ha : 0 < Da) (hb : 0 < Db) {a b : IP}
    (h : (a.toPoly Da).mul (b.toPoly Db) = none) : a.mul b = none := by
  cases hm : a.mul b with
  | none => rfl
  | some r => rw [IP.toPoly_mul ha hb hm] at h; simp at h

theorem IP.toPoly_one_readShift (a : IP) :
    (a.toPoly 1).readShift = a.readShift := by
  have hr : ∀ z : ℤ, TailCompiler.readInt (z : ℚ) = some z := by
    intro z
    simp [TailCompiler.readInt]
  simp only [IP.toPoly_eq, TailCompiler.Poly.readShift, IP.readShift, Nat.cast_one, div_one]
  by_cases hq : a.q = 0
  · simp [hq, hr]
  · have : (a.q : ℚ) ≠ 0 := by exact_mod_cast hq
    simp [hq, this]

/-! ### Spans, pieces, series -/

structure ISpan where
  lo : Pt
  hi : Pt

def ISpan.Ok (s : ISpan) : Prop := s.lo.Ok ∧ s.hi.Ok

def ISpan.toSpan (s : ISpan) : TailCompiler.Span := ⟨s.lo.toRat, s.hi.toRat⟩

structure IPc (α : Type) where
  span : ISpan
  val : α

abbrev ISer (α : Type) := List (IPc α)

def IPc.toPiece {α β : Type} (f : α → β) (p : IPc α) : TailCompiler.Piece β :=
  ⟨p.span.toSpan, f p.val⟩

/-- The plain series of an integer series, under a value map. -/
def ser {α β : Type} (f : α → β) (xs : ISer α) : TailCompiler.Series β := xs.map (IPc.toPiece f)

def SerOk {α : Type} (xs : ISer α) : Prop := ∀ p ∈ xs, p.span.Ok

def onePiece {α : Type} (s : ISpan) (a : α) : ISer α := [⟨s, a⟩]

def mapPieces {α β : Type} (f : α → β) (xs : ISer α) : ISer β :=
  xs.map fun x => ⟨x.span, f x.val⟩

def ISpan.contains (o i : ISpan) : Bool := o.lo.le i.lo && i.hi.le o.hi

def refinePieces {α β : Type} (f : ISpan → α → Option (ISer β)) (xs : ISer α) :
    Option (ISer β) :=
  (TailCompiler.traverse (fun x => do
    let ys ← f x.span x.val
    if ys.all (fun y => x.span.contains y.span) then some ys else none) xs).map List.flatten

def overlayRow {α β : Type} (x : IPc α) : ISer β → ISer (α × β) × ISer β
  | [] => ([], [])
  | y :: ys =>
    if y.span.hi.le x.span.lo then overlayRow x ys
    else if x.span.hi.le y.span.lo then ([], y :: ys)
    else
      let s : ISpan := ⟨x.span.lo.max y.span.lo, x.span.hi.min y.span.hi⟩
      let z : IPc (α × β) := ⟨s, x.val, y.val⟩
      if x.span.hi.lt y.span.hi then ([z], y :: ys)
      else if x.span.hi.eq y.span.hi then ([z], ys)
      else
        let (out, rest) := overlayRow x ys
        (z :: out, rest)

def overlay {α β : Type} : ISer α → ISer β → ISer (α × β)
  | [], _ => []
  | x :: xs, ys =>
    let (out, rest) := overlayRow x ys
    out ++ overlay xs rest

/-! ### Correspondence -/

section lemmas

variable {α β α' β' : Type}

theorem onePiece_ser (φ : α → α') (s : ISpan) (a : α) :
    ser φ (onePiece s a) = TailCompiler.onePiece s.toSpan (φ a) := rfl

theorem onePiece_ok (s : ISpan) (a : α) (h : s.Ok) : SerOk (onePiece s a) := by
  intro p hp
  simp only [onePiece, List.mem_singleton] at hp
  subst hp; exact h

theorem mapPieces_ser (f : α → β) (f' : α' → β') (φ : α → α') (ψ : β → β')
    (h : ∀ a, ψ (f a) = f' (φ a)) (xs : ISer α) :
    ser ψ (mapPieces f xs) = TailCompiler.mapPieces f' (ser φ xs) := by
  simp only [ser, mapPieces, TailCompiler.mapPieces, List.map_map]
  apply List.map_congr_left
  intro x _
  simp [IPc.toPiece, Function.comp, h]

theorem mapPieces_ok (f : α → β) (xs : ISer α) (h : SerOk xs) : SerOk (mapPieces f xs) := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact h x hx

theorem traverse_ser {A B A' B' : Type} (g : A → Option B) (gP : A' → Option B')
    (φ : A → A') (ψ : B → B') :
    ∀ (xs : List A) (ys : List B),
      (∀ x ∈ xs, ∀ y, g x = some y → gP (φ x) = some (ψ y)) →
      TailCompiler.traverse g xs = some ys →
      TailCompiler.traverse gP (xs.map φ) = some (ys.map ψ)
  | [], ys, _, h => by
    simp only [TailCompiler.traverse] at h
    have := Option.some.inj h
    subst this
    rfl
  | a :: as, ys, hg, h => by
    simp only [TailCompiler.traverse] at h
    cases hb : g a with
    | none => simp [hb, bind, Option.bind] at h
    | some b =>
      cases hbs : TailCompiler.traverse g as with
      | none => simp [hb, hbs, bind, Option.bind] at h
      | some bs =>
        simp only [hb, hbs, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        have h1 := hg a List.mem_cons_self b hb
        have h2 := traverse_ser g gP φ ψ as bs
          (fun x hx y hy => hg x (List.mem_cons_of_mem _ hx) y hy) hbs
        simp only [List.map_cons, TailCompiler.traverse, h1, h2, bind, Option.bind, pure]

theorem traverse_mem {A B : Type} (g : A → Option B) (P : B → Prop) :
    ∀ (xs : List A) (ys : List B),
      (∀ x ∈ xs, ∀ y, g x = some y → P y) →
      TailCompiler.traverse g xs = some ys → ∀ y ∈ ys, P y
  | [], ys, _, h => by
    simp only [TailCompiler.traverse] at h
    have := Option.some.inj h
    subst this
    simp
  | a :: as, ys, hg, h => by
    simp only [TailCompiler.traverse] at h
    cases hb : g a with
    | none => simp [hb, bind, Option.bind] at h
    | some b =>
      cases hbs : TailCompiler.traverse g as with
      | none => simp [hb, hbs, bind, Option.bind] at h
      | some bs =>
        simp only [hb, hbs, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hg a List.mem_cons_self _ hb
        · exact traverse_mem g P as bs
            (fun x hx y hy => hg x (List.mem_cons_of_mem _ hx) y hy) hbs y hy

theorem ISpan.contains_iff {o i : ISpan} (ho : o.Ok) (hi : i.Ok) :
    o.contains i = true ↔ o.toSpan.contains i.toSpan = true := by
  unfold ISpan.contains TailCompiler.Span.contains ISpan.toSpan
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [Pt.le_iff ho.1 hi.1, Pt.le_iff hi.2 ho.2]

/-- `refinePieces` on integer series corresponds to the plain one. -/
theorem refinePieces_ser (φ : α → α') (ψ : β → β')
    (f : ISpan → α → Option (ISer β))
    (fP : TailCompiler.Span → α' → Option (TailCompiler.Series β'))
    (hf : ∀ w a r, w.Ok → f w a = some r → SerOk r ∧ fP w.toSpan (φ a) = some (ser ψ r))
    (xs : ISer α) (hx : SerOk xs) (ys : ISer β)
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
          obtain ⟨hro, hfp⟩ := hf x.span x.val r0 hxo hfx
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

theorem ite_t {c : Prop} [Decidable c] {γ : Type} {a b : γ} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {c : Prop} [Decidable c] {γ : Type} {a b : γ} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem overlayRow_ser (φ : α → α') (ψ : β → β') (x : IPc α) (hx : x.span.Ok) :
    ∀ (ys : ISer β), SerOk ys →
      (SerOk (overlayRow x ys).1 ∧ SerOk (overlayRow x ys).2) ∧
      ((ser (Prod.map φ ψ) (overlayRow x ys).1, ser ψ (overlayRow x ys).2) =
        TailCompiler.overlayRow (x.toPiece φ) (ser ψ ys))
  | [], _ => by
    simp [overlayRow, TailCompiler.overlayRow, ser, SerOk]
  | y :: ys, hys => by
    have hy : y.span.Ok := hys y List.mem_cons_self
    have hrest : SerOk ys := fun p hp => hys p (List.mem_cons_of_mem _ hp)
    have ih := overlayRow_ser φ ψ x hx ys hrest
    have hser : ser ψ (y :: ys) = y.toPiece ψ :: ser ψ ys := rfl
    rw [hser, TailCompiler.overlayRow]
    by_cases h1 : y.span.hi.le x.span.lo = true
    · have h1' : (y.toPiece ψ).span.upper ≤ (x.toPiece φ).span.lower :=
        (Pt.le_iff hy.2 hx.1).mp h1
      rw [ite_t h1']
      simp only [overlayRow, h1, ↓reduceIte]
      exact ih
    · have h1' : ¬ (y.toPiece ψ).span.upper ≤ (x.toPiece φ).span.lower :=
        fun h => h1 ((Pt.le_iff hy.2 hx.1).mpr h)
      rw [ite_f h1']
      by_cases h2 : x.span.hi.le y.span.lo = true
      · have h2' : (x.toPiece φ).span.upper ≤ (y.toPiece ψ).span.lower :=
          (Pt.le_iff hx.2 hy.1).mp h2
        rw [ite_t h2']
        simp only [overlayRow, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨by simp [SerOk], hys⟩, rfl⟩
      · have h2' : ¬ (x.toPiece φ).span.upper ≤ (y.toPiece ψ).span.lower :=
          fun h => h2 ((Pt.le_iff hx.2 hy.1).mpr h)
        rw [ite_f h2']
        have hlo : (x.span.lo.max y.span.lo).Ok := Pt.max_ok hx.1 hy.1
        have hhi : (x.span.hi.min y.span.hi).Ok := Pt.min_ok hx.2 hy.2
        have hzok : (⟨x.span.lo.max y.span.lo, x.span.hi.min y.span.hi⟩ : ISpan).Ok := ⟨hlo, hhi⟩
        have hz : IPc.toPiece (Prod.map φ ψ)
            (⟨⟨x.span.lo.max y.span.lo, x.span.hi.min y.span.hi⟩, x.val, y.val⟩ : IPc (α × β)) =
            (⟨⟨Max.max (x.toPiece φ).span.lower (y.toPiece ψ).span.lower,
               Min.min (x.toPiece φ).span.upper (y.toPiece ψ).span.upper⟩,
              (x.toPiece φ).value, (y.toPiece ψ).value⟩ : TailCompiler.Piece (α' × β')) := by
          simp only [IPc.toPiece, ISpan.toSpan, Prod.map, Pt.max_toRat hx.1 hy.1,
            Pt.min_toRat hx.2 hy.2]
        by_cases h3 : x.span.hi.lt y.span.hi = true
        · have h3' : (x.toPiece φ).span.upper < (y.toPiece ψ).span.upper :=
            (Pt.lt_iff hx.2 hy.2).mp h3
          rw [ite_t h3']
          simp only [overlayRow, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro p hp
            simp only [List.mem_singleton] at hp
            subst hp; exact hzok
          · exact hys
          · simp only [ser, List.map_cons, List.map_nil, hz]
        · have h3' : ¬ (x.toPiece φ).span.upper < (y.toPiece ψ).span.upper :=
            fun h => h3 ((Pt.lt_iff hx.2 hy.2).mpr h)
          rw [ite_f h3']
          by_cases h4 : x.span.hi.eq y.span.hi = true
          · have h4' : (x.toPiece φ).span.upper = (y.toPiece ψ).span.upper :=
              (Pt.eq_iff hx.2 hy.2).mp h4
            rw [ite_t h4']
            simp only [overlayRow, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨?_, hrest⟩, ?_⟩
            · intro p hp
              simp only [List.mem_singleton] at hp
              subst hp; exact hzok
            · simp only [ser, List.map_cons, List.map_nil, hz]
          · have h4' : ¬ (x.toPiece φ).span.upper = (y.toPiece ψ).span.upper :=
              fun h => h4 ((Pt.eq_iff hx.2 hy.2).mpr h)
            rw [ite_f h4']
            rcases hr : overlayRow x ys with ⟨out, rest⟩
            rcases hp : TailCompiler.overlayRow (x.toPiece φ) (ser ψ ys) with ⟨out', rest'⟩
            rw [hr, hp] at ih
            obtain ⟨⟨ho1, ho2⟩, he⟩ := ih
            simp only [Prod.mk.injEq] at he
            simp only [overlayRow, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, hr]
            refine ⟨⟨?_, ho2⟩, ?_⟩
            · intro p hp'
              rcases List.mem_cons.mp hp' with rfl | hp'
              · exact hzok
              · exact ho1 p hp'
            · simp only [ser, List.map_cons, hz] at he ⊢
              rw [he.1, he.2]

theorem overlay_ser (φ : α → α') (ψ : β → β') :
    ∀ (xs : ISer α) (ys : ISer β), SerOk xs → SerOk ys →
      SerOk (overlay xs ys) ∧
      ser (Prod.map φ ψ) (overlay xs ys) = TailCompiler.overlay (ser φ xs) (ser ψ ys)
  | [], _, _, _ => by simp [overlay, TailCompiler.overlay, ser, SerOk]
  | x :: xs, ys, hxs, hys => by
    have hx : x.span.Ok := hxs x List.mem_cons_self
    have hrest : SerOk xs := fun p hp => hxs p (List.mem_cons_of_mem _ hp)
    obtain ⟨⟨ho1, ho2⟩, he⟩ := overlayRow_ser φ ψ x hx ys hys
    rcases hr : overlayRow x ys with ⟨out, rest⟩
    rw [hr] at ho1 ho2 he
    obtain ⟨ih1, ih2⟩ := overlay_ser φ ψ xs rest hrest ho2
    have hser : ser φ (x :: xs) = x.toPiece φ :: ser φ xs := rfl
    rw [hser, TailCompiler.overlay]
    rcases hp : TailCompiler.overlayRow (x.toPiece φ) (ser ψ ys) with ⟨out', rest'⟩
    rw [hp] at he
    simp only [Prod.mk.injEq] at he
    simp only [overlay, hr]
    refine ⟨?_, ?_⟩
    · intro p hp''
      rcases List.mem_append.mp hp'' with h | h
      · exact ho1 p h
      · exact ih1 p h
    · simp only [ser, List.map_append] at he ih2 ⊢
      rw [he.1, ← he.2, ih2]

end lemmas

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
