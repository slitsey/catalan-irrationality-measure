module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntTailPhase

/-! # Integer evaluator, IE7c: coefficients, floors and residues of the tail

`coeffPoly` reads a coefficient at the tail denominator `D` (and fails with `none` when `D` is not a
multiple of the factor's denominator), `floorData` reads the affine data of a floor, and
`floorSeries` is the integer twin of `TailCompiler.floorSeries`: its breakpoints `(k D - B0) / C0`
are unnormalised integer points, its floors are integer divisions.  Every lemma is one direction:
if the integer function returns a value, the plain one returns the corresponding plain value.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail

open CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-! ### Definitions -/

def indexPoly (env : List IP) : ICoeff → Option IP
  | .constant z => some ⟨z, 0, 0⟩
  | .index i => some (env[i]?.getD IP.zero)
  | .add a b => do pure ((← indexPoly env a).add (← indexPoly env b))
  | .mul a b => do (← indexPoly env a).mul (← indexPoly env b)

/-- A coefficient at scale `D`; `none` when the factor's denominator does not divide `D`. -/
def coeffPoly (D : ℕ) (env : List IP) (a : Coeff) : Option IP :=
  if D % a.factor.den = 0 then
    (indexPoly env a.index).map fun p =>
      let m : ℤ := a.factor.num * ((D / a.factor.den : ℕ) : ℤ)
      ⟨m * p.c, m * p.l, m * p.q⟩
  else none

/-- The point `n / c`, with a positive denominator. -/
def mkPt (n c : ℤ) : Pt := if 0 < c then ⟨n, c.toNat⟩ else ⟨-n, (-c).toNat⟩

def floorPt (p : Pt) : ℤ := p.num / (p.den : ℤ)
def ceilPt (p : Pt) : ℤ := -((-p.num) / (p.den : ℤ))

/-- The data `(B0, C0, d)` of a floor: base and slope at scale `D`, and the integral period increment. -/
def floorData (D : ℕ) (P : ℤ) (env : List IP) (a : Affine) : Option (ℤ × ℤ × ℤ) := do
  let b ← coeffPoly D env a.intercept
  let c ← coeffPoly D env a.slope
  if b.q ≠ 0 ∨ !(c.l == 0 && c.q == 0) then none else
    match a.coord with
    | .reciprocal =>
      let t := b.l + P * c.c
      if t % (D : ℤ) = 0 then some (b.c, c.c, t / (D : ℤ)) else none
    | .physical =>
      if c.c = 0 then (if b.l % (D : ℤ) = 0 then some (b.c, 0, b.l / (D : ℤ)) else none) else none

def floorPiece (D : ℕ) (s : ISpan) (B0 C0 d k : ℤ) : Option (IPc IP) :=
  let x := mkPt (k * (D : ℤ) - B0) C0
  let y := mkPt ((k + 1) * (D : ℤ) - B0) C0
  let l := s.lo.max (x.min y)
  let r := s.hi.min (x.max y)
  if l.lt r then some ⟨⟨l, r⟩, ⟨k, d, 0⟩⟩ else none

def floorSeries (D : ℕ) (s : ISpan) (B0 C0 d : ℤ) : ISer IP :=
  if C0 = 0 then onePiece s ⟨B0 / (D : ℤ), d, 0⟩ else
    let x : Pt := ⟨B0 * (s.lo.den : ℤ) + C0 * s.lo.num, D * s.lo.den⟩
    let y : Pt := ⟨B0 * (s.hi.den : ℤ) + C0 * s.hi.num, D * s.hi.den⟩
    let lo := floorPt (x.min y)
    let hi := ceilPt (x.max y) - 1
    let ks := GExpr.indices lo hi
    ((if 0 < C0 then ks else ks.reverse).filterMap (floorPiece D s B0 C0 d))

def modPoly (m : ℕ) (a : IP) : Option IP :=
  if m = 0 then some a else
    match a.readShift with
    | none => none
    | some (c, d) => if d % (m : ℤ) = 0 then some ⟨c % (m : ℤ), 0, 0⟩ else none

/-! ### Correspondence -/

section lemmas

theorem toPoly_one_mk (k d : ℤ) :
    IP.toPoly 1 ⟨k, d, 0⟩ = (⟨(k : ℚ), (d : ℚ), 0⟩ : TailCompiler.Poly) := by
  simp [IP.toPoly_eq]

theorem toPoly_zero (D : ℕ) : IP.toPoly D IP.zero = TailCompiler.Poly.zero := by
  simp [IP.toPoly_eq, IP.zero, TailCompiler.Poly.zero]

theorem indexPoly_eq (env : List IP) :
    ∀ (a : ICoeff) (p : IP), indexPoly env a = some p →
      TailCompiler.indexPoly (env.map (IP.toPoly 1)) a = some (p.toPoly 1)
  | .constant z, p, h => by
    simp only [indexPoly] at h
    have := Option.some.inj h
    subst this
    simp [TailCompiler.indexPoly, IP.toPoly_eq, TailCompiler.Poly.const]
  | .index i, p, h => by
    simp only [indexPoly] at h
    have := Option.some.inj h
    subst this
    simp only [TailCompiler.indexPoly, List.getElem?_map]
    cases hi : env[i]? with
    | none => simp [toPoly_zero]
    | some e => simp
  | .add a b, p, h => by
    simp only [indexPoly] at h
    cases h1 : indexPoly env a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : indexPoly env b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind, pure] at h
        have := Option.some.inj h
        subst this
        simp only [TailCompiler.indexPoly, indexPoly_eq env a x h1, indexPoly_eq env b y h2, bind,
          Option.bind, pure, IP.toPoly_add]
  | .mul a b, p, h => by
    simp only [indexPoly] at h
    cases h1 : indexPoly env a with
    | none => simp [h1, bind, Option.bind] at h
    | some x =>
      cases h2 : indexPoly env b with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some y =>
        simp only [h1, h2, bind, Option.bind] at h
        have e := IP.toPoly_mul Nat.one_pos Nat.one_pos h
        simp only [Nat.one_mul] at e
        simp only [TailCompiler.indexPoly, indexPoly_eq env a x h1, indexPoly_eq env b y h2, bind,
          Option.bind, e]

theorem coeffPoly_eq {D : ℕ} (hD : 0 < D) (env : List IP) (a : Coeff) {p : IP}
    (h : coeffPoly D env a = some p) :
    TailCompiler.coeffPoly (env.map (IP.toPoly 1)) a = some (p.toPoly D) := by
  unfold coeffPoly at h
  split at h
  · rename_i hm
    cases hi : indexPoly env a.index with
    | none => simp [hi] at h
    | some q =>
      simp only [hi, Option.map_some] at h
      have hp := Option.some.inj h
      subst hp
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
      have hdiv : D / a.factor.den = k := by
        rw [hk]; exact Nat.mul_div_cancel_left k a.factor.den_pos
      have hden : (0 : ℚ) < a.factor.den := by exact_mod_cast a.factor.den_pos
      have hk0 : (0 : ℚ) < k := by
        have : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · rw [h0] at hk; omega
          · exact h0
        exact_mod_cast this
      have hDq : (D : ℚ) = a.factor.den * k := by exact_mod_cast hk
      have hf : a.factor = (a.factor.num : ℚ) / a.factor.den := (Rat.num_div_den _).symm
      simp only [TailCompiler.coeffPoly, indexPoly_eq env a.index q hi, Option.map_some,
        TailCompiler.Poly.scale, IP.toPoly_eq, hdiv]
      congr 1
      simp only [TailCompiler.Poly.mk.injEq]
      push_cast
      rw [hDq]
      have hmul : a.factor * (a.factor.den : ℚ) = a.factor.num := Rat.mul_den_eq_num a.factor
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
      · linear_combination (q.c : ℚ) * hmul
      · linear_combination (q.l : ℚ) * hmul
      · linear_combination (q.q : ℚ) * hmul
  · simp at h

theorem readInt_div {D : ℕ} (hD : 0 < D) (t : ℤ) (h : t % (D : ℤ) = 0) :
    TailCompiler.readInt ((t : ℚ) / D) = some (t / (D : ℤ)) := by
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : ((t : ℚ) / D) = (((t / (D : ℤ)) : ℤ) : ℚ) := by
    have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)
    have h2 : ((((t / (D : ℤ)) : ℤ) * (D : ℤ) : ℤ) : ℚ) = (t : ℚ) := by rw [this]
    push_cast at h2
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
    linarith
  rw [e]
  simp [TailCompiler.readInt]

theorem floorData_eq {D : ℕ} (hD : 0 < D) (P : ℕ) (env : List IP) (a : Affine) {B0 C0 d : ℤ}
    (h : floorData D (P : ℤ) env a = some (B0, C0, d)) :
    TailCompiler.floorData (P : ℚ) (env.map (IP.toPoly 1)) a =
      some ((B0 : ℚ) / D, (C0 : ℚ) / D, d) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold floorData at h
  cases hb : coeffPoly D env a.intercept with
  | none => simp [hb, bind, Option.bind] at h
  | some b =>
    cases hc : coeffPoly D env a.slope with
    | none => simp [hb, hc, bind, Option.bind] at h
    | some c =>
      simp only [hb, hc, bind, Option.bind] at h
      by_cases hcond : (b.q ≠ 0 ∨ ((!(c.l == 0 && c.q == 0)) = true))
      · rw [ite_t hcond] at h; simp at h
      · rw [ite_f hcond] at h
        have hq : b.q = 0 := by
          by_contra hne; exact hcond (Or.inl hne)
        have hl : c.l = 0 ∧ c.q = 0 := by
          by_contra hne
          apply hcond; right
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          by_cases h1 : c.l = 0
          · right; intro h2; exact hne ⟨h1, h2⟩
          · left; exact h1
        unfold TailCompiler.floorData
        rw [coeffPoly_eq hD env _ hb, coeffPoly_eq hD env _ hc]
        simp only [bind, Option.bind]
        have hbq : (b.toPoly D).q = 0 := by simp [IP.toPoly_eq, hq]
        have hcl : (c.toPoly D).isConstant = true := by
          simp [TailCompiler.Poly.isConstant, IP.toPoly_eq, hl.1, hl.2]
        have hcc : ¬ ((b.toPoly D).q ≠ 0 ∨ ((!(c.toPoly D).isConstant) = true)) := by
          simp [hbq, hcl]
        rw [ite_f hcc]
        cases hco : a.coord with
        | reciprocal =>
          rw [hco] at h
          simp only at h ⊢
          by_cases ht : (b.l + (P : ℤ) * c.c) % (D : ℤ) = 0
          · rw [ite_t ht] at h
            have hh := Option.some.inj h
            have e : (b.toPoly D).l + (P : ℚ) * (c.toPoly D).c = (((b.l + (P : ℤ) * c.c : ℤ)) : ℚ) / D := by
              simp only [IP.toPoly_eq]; push_cast; field_simp
            simp only [e, readInt_div hD _ ht, bind, Option.bind, pure]
            simp only [Prod.mk.injEq] at hh
            obtain ⟨rfl, rfl, rfl⟩ := hh
            simp [IP.toPoly_eq]
          · rw [ite_f ht] at h; simp at h
        | physical =>
          rw [hco] at h
          simp only at h ⊢
          by_cases h0 : c.c = 0
          · rw [ite_t h0] at h
            by_cases hm : b.l % (D : ℤ) = 0
            · rw [ite_t hm] at h
              have hh := Option.some.inj h
              have hc0 : (c.toPoly D).c = 0 := by simp [IP.toPoly_eq, h0]
              rw [ite_t hc0]
              simp only [readInt_div hD _ hm, bind, Option.bind, pure, IP.toPoly_eq]
              simp only [Prod.mk.injEq] at hh
              obtain ⟨rfl, rfl, rfl⟩ := hh
              simp
            · rw [ite_f hm] at h; simp at h
          · rw [ite_f h0] at h; simp at h

theorem modPoly_eq (m : ℕ) {a r : IP} (h : modPoly m a = some r) :
    TailCompiler.modPoly m (a.toPoly 1) = some (r.toPoly 1) := by
  unfold modPoly at h
  unfold TailCompiler.modPoly
  by_cases hm : m = 0
  · rw [ite_t hm] at h ⊢
    have := Option.some.inj h
    subst this; rfl
  · rw [ite_f hm] at h ⊢
    rw [IP.toPoly_one_readShift]
    cases hr : a.readShift with
    | none => simp [hr] at h
    | some cd =>
      obtain ⟨c, d⟩ := cd
      simp only [hr, bind, Option.bind] at h ⊢
      by_cases hd : d % (m : ℤ) = 0
      · rw [ite_t hd] at h ⊢
        have := Option.some.inj h
        subst this
        simp [IP.toPoly_eq, TailCompiler.Poly.const]
      · rw [ite_f hd] at h; simp at h

theorem mkPt_ok {c : ℤ} (hc : c ≠ 0) (n : ℤ) : (mkPt n c).Ok := by
  unfold mkPt Pt.Ok
  split
  · rename_i h; show 0 < c.toNat; omega
  · rename_i h; show 0 < (-c).toNat; omega

theorem mkPt_toRat {c : ℤ} (hc : c ≠ 0) (n : ℤ) : (mkPt n c).toRat = (n : ℚ) / c := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  unfold mkPt Pt.toRat
  split
  · rename_i h
    have : ((c.toNat : ℕ) : ℚ) = (c : ℚ) := by
      have := Int.toNat_of_nonneg h.le
      exact_mod_cast this
    simp only [this]
  · rename_i h
    have hn : c < 0 := lt_of_le_of_ne (not_lt.mp h) hc
    have : (((-c).toNat : ℕ) : ℚ) = -(c : ℚ) := by
      have h2 := Int.toNat_of_nonneg (by omega : 0 ≤ -c)
      have h3 : ((((-c).toNat : ℕ) : ℤ) : ℚ) = ((-c : ℤ) : ℚ) := by rw [h2]
      push_cast at h3
      exact_mod_cast h3
    simp only [this]
    push_cast
    rw [div_neg, neg_div, neg_neg]

theorem floorPt_eq {p : Pt} (hp : p.Ok) : ⌊p.toRat⌋ = floorPt p := by
  unfold Pt.toRat floorPt
  exact Rat.floor_intCast_div_natCast p.num p.den

theorem ceilPt_eq {p : Pt} (hp : p.Ok) : ⌈p.toRat⌉ = ceilPt p := by
  unfold ceilPt
  have h : p.toRat = -(((-p.num : ℤ) : ℚ) / (p.den : ℚ)) := by
    unfold Pt.toRat; push_cast; ring
  rw [h, Int.ceil_neg, Rat.floor_intCast_div_natCast]

theorem floorPiece_eq {D : ℕ} (hD : 0 < D) {s : ISpan} (hs : s.Ok) {B0 C0 : ℤ} (hC : C0 ≠ 0)
    (d k : ℤ) :
    ((floorPiece D s B0 C0 d k).map (IPc.toPiece (IP.toPoly 1)) =
      TailCompiler.floorPiece s.toSpan ((B0 : ℚ) / D) ((C0 : ℚ) / D) d k) ∧
    (∀ p ∈ floorPiece D s B0 C0 d k, p.span.Ok) := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hCq : (C0 : ℚ) ≠ 0 := by exact_mod_cast hC
  have hxo := mkPt_ok hC (k * (D : ℤ) - B0)
  have hyo := mkPt_ok hC ((k + 1) * (D : ℤ) - B0)
  have hx : (mkPt (k * (D : ℤ) - B0) C0).toRat = ((k : ℚ) - (B0 : ℚ) / D) / ((C0 : ℚ) / D) := by
    rw [mkPt_toRat hC]; push_cast; field_simp
  have hy : (mkPt ((k + 1) * (D : ℤ) - B0) C0).toRat =
      (((k : ℚ) + 1) - (B0 : ℚ) / D) / ((C0 : ℚ) / D) := by
    rw [mkPt_toRat hC]; push_cast; field_simp
  have hmin := Pt.min_ok hxo hyo
  have hmax := Pt.max_ok hxo hyo
  have hl := Pt.max_ok hs.1 hmin
  have hr := Pt.min_ok hs.2 hmax
  have hlt := Pt.lt_iff hl hr
  rw [Pt.max_toRat hs.1 hmin, Pt.min_toRat hxo hyo, Pt.min_toRat hs.2 hmax,
    Pt.max_toRat hxo hyo, hx, hy] at hlt
  unfold floorPiece TailCompiler.floorPiece
  simp only [ISpan.toSpan]
  by_cases hc : (s.lo.max ((mkPt (k * (D : ℤ) - B0) C0).min (mkPt ((k + 1) * (D : ℤ) - B0) C0))).lt
      (s.hi.min ((mkPt (k * (D : ℤ) - B0) C0).max (mkPt ((k + 1) * (D : ℤ) - B0) C0))) = true
  · have hc' := hlt.mp hc
    simp only [hc, hc', ↓reduceIte]
    refine ⟨?_, ?_⟩
    · simp only [Option.map_some, IPc.toPiece, ISpan.toSpan, toPoly_one_mk]
      rw [Pt.max_toRat hs.1 hmin, Pt.min_toRat hxo hyo, Pt.min_toRat hs.2 hmax,
        Pt.max_toRat hxo hyo, hx, hy]
    · intro p hp
      simp only [Option.mem_def, Option.some.injEq] at hp
      subst hp
      exact ⟨hl, hr⟩
  · have hc' : ¬ (max s.lo.toRat (min (((k : ℚ) - (B0 : ℚ) / D) / ((C0 : ℚ) / D))
          ((((k : ℚ) + 1) - (B0 : ℚ) / D) / ((C0 : ℚ) / D))) <
        min s.hi.toRat (max (((k : ℚ) - (B0 : ℚ) / D) / ((C0 : ℚ) / D))
          ((((k : ℚ) + 1) - (B0 : ℚ) / D) / ((C0 : ℚ) / D)))) := fun h => hc (hlt.mpr h)
    simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, fun p hp => by simp at hp⟩

theorem filterMap_map_opt {γ α β : Type} (f : γ → Option α) (g : α → β) :
    ∀ L : List γ, (L.filterMap f).map g = L.filterMap (fun k => (f k).map g)
  | [] => rfl
  | k :: L => by
    cases hk : f k with
    | none => simp [List.filterMap_cons, hk, filterMap_map_opt f g L]
    | some a => simp [List.filterMap_cons, hk, filterMap_map_opt f g L]

theorem floorSeries_eq {D : ℕ} (hD : 0 < D) {s : ISpan} (hs : s.Ok) (B0 C0 d : ℤ) :
    SerOk (floorSeries D s B0 C0 d) ∧
    ser (IP.toPoly 1) (floorSeries D s B0 C0 d) =
      TailCompiler.floorSeries s.toSpan ((B0 : ℚ) / D) ((C0 : ℚ) / D) d := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  by_cases hC : C0 = 0
  · subst hC
    unfold floorSeries TailCompiler.floorSeries
    simp only [ite_true, Int.cast_zero, zero_div, onePiece_ser, toPoly_one_mk]
    refine ⟨onePiece_ok _ _ hs, ?_⟩
    have : ⌊(B0 : ℚ) / D⌋ = B0 / (D : ℤ) := Rat.floor_intCast_div_natCast B0 D
    rw [this]
  · have hCq : (C0 : ℚ) ≠ 0 := by exact_mod_cast hC
    have hCd : (C0 : ℚ) / D ≠ 0 := div_ne_zero hCq hDq
    have hsl := hs.1
    have hsh := hs.2
    have hxo : (Pt.Ok ⟨B0 * (s.lo.den : ℤ) + C0 * s.lo.num, D * s.lo.den⟩) := by
      show 0 < D * s.lo.den
      exact Nat.mul_pos hD hs.1
    have hyo : (Pt.Ok ⟨B0 * (s.hi.den : ℤ) + C0 * s.hi.num, D * s.hi.den⟩) := by
      show 0 < D * s.hi.den
      exact Nat.mul_pos hD hs.2
    have hxq : (Pt.toRat ⟨B0 * (s.lo.den : ℤ) + C0 * s.lo.num, D * s.lo.den⟩) =
        (B0 : ℚ) / D + (C0 : ℚ) / D * s.toSpan.lower := by
      have h1 : (s.lo.den : ℚ) ≠ 0 := by exact_mod_cast hs.1.ne'
      simp only [Pt.toRat, ISpan.toSpan]
      push_cast
      field_simp
    have hyq : (Pt.toRat ⟨B0 * (s.hi.den : ℤ) + C0 * s.hi.num, D * s.hi.den⟩) =
        (B0 : ℚ) / D + (C0 : ℚ) / D * s.toSpan.upper := by
      have h1 : (s.hi.den : ℚ) ≠ 0 := by exact_mod_cast hs.2.ne'
      simp only [Pt.toRat, ISpan.toSpan]
      push_cast
      field_simp
    have hmin := Pt.min_ok hxo hyo
    have hmax := Pt.max_ok hxo hyo
    have e1 : ⌊min ((B0 : ℚ) / D + (C0 : ℚ) / D * s.toSpan.lower)
        ((B0 : ℚ) / D + (C0 : ℚ) / D * s.toSpan.upper)⌋ =
        floorPt (Pt.min ⟨B0 * (s.lo.den : ℤ) + C0 * s.lo.num, D * s.lo.den⟩
          ⟨B0 * (s.hi.den : ℤ) + C0 * s.hi.num, D * s.hi.den⟩) := by
      rw [← floorPt_eq hmin, Pt.min_toRat hxo hyo, hxq, hyq]
    have e2 : ⌈max ((B0 : ℚ) / D + (C0 : ℚ) / D * s.toSpan.lower)
        ((B0 : ℚ) / D + (C0 : ℚ) / D * s.toSpan.upper)⌉ =
        ceilPt (Pt.max ⟨B0 * (s.lo.den : ℤ) + C0 * s.lo.num, D * s.lo.den⟩
          ⟨B0 * (s.hi.den : ℤ) + C0 * s.hi.num, D * s.hi.den⟩) := by
      rw [← ceilPt_eq hmax, Pt.max_toRat hxo hyo, hxq, hyq]
    unfold floorSeries TailCompiler.floorSeries
    rw [ite_f hC, ite_f hCd]
    simp only []
    rw [e1, e2]
    have hpos : (0 < (C0 : ℚ) / D) ↔ 0 < C0 := by
      rw [div_pos_iff_of_pos_right (by exact_mod_cast hD)]
      exact Int.cast_pos
    have hpiece := fun k => floorPiece_eq (B0 := B0) hD hs hC d k
    -- the list of indices and its order
    have hks : ∀ ks : List ℤ,
        ((ks.filterMap (floorPiece D s B0 C0 d)).map (IPc.toPiece (IP.toPoly 1)) =
          ks.filterMap (TailCompiler.floorPiece s.toSpan ((B0 : ℚ) / D) ((C0 : ℚ) / D) d)) ∧
        SerOk (ks.filterMap (floorPiece D s B0 C0 d)) := by
      intro ks
      refine ⟨?_, ?_⟩
      · have hf : (fun k => Option.map (IPc.toPiece (IP.toPoly 1)) (floorPiece D s B0 C0 d k)) =
            TailCompiler.floorPiece s.toSpan ((B0 : ℚ) / D) ((C0 : ℚ) / D) d :=
          funext fun k => (hpiece k).1
        rw [filterMap_map_opt, hf]
      · intro p hp
        obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hp
        exact (hpiece k).2 p hk
    by_cases hp : 0 < C0
    · rw [ite_t hp, ite_t (hpos.mpr hp)]
      exact ⟨(hks _).2, (hks _).1⟩
    · rw [ite_f hp, ite_f (fun h => hp (hpos.mp h))]
      exact ⟨(hks _).2, (hks _).1⟩

end lemmas

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Tail
