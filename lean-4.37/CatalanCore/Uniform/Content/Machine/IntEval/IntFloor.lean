module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntClip
public import CatalanCore.Uniform.Content.Machine.HeadCompile

/-! # Integer evaluator, IE3: floor runs and integer expressions

`floorRunsI` is `Kernel.floorRuns` with the floors read by integer division of an integer fraction,
the two threshold atoms built from integer data (a positive integer multiple of the plain scaled
atoms, `thrI_rep`), clipping by `clippedI` and the same structural `sortFuel` on integer-point keys.
`floorRunsI_toRun`: mapping `toRun` gives exactly `Kernel.floorRuns`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
open CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile (Run)
open CatalanCore.Uniform.Content.BankShared.Check (sortFuel mergeFuel)

/-! ### `sortFuel` commutes with a key-preserving map -/

theorem mergeFuel_map {α β : Type} (g : α → β) (le : β → β → Bool) :
    ∀ (fuel : ℕ) (xs ys : List α),
      mergeFuel le fuel (xs.map g) (ys.map g) =
        (mergeFuel (fun a b => le (g a) (g b)) fuel xs ys).map g
  | 0, xs, ys => by simp [mergeFuel]
  | n + 1, [], ys => by simp [mergeFuel]
  | n + 1, x :: xs, [] => by simp [mergeFuel]
  | n + 1, x :: xs, y :: ys => by
    simp only [List.map_cons, mergeFuel]
    by_cases h : le (g x) (g y) = true
    · have ih := mergeFuel_map g le n xs (y :: ys)
      simp only [List.map_cons] at ih
      simp only [h, if_true, List.map_cons]
      rw [ih]
    · have h' : le (g x) (g y) = false := by simpa using h
      have ih := mergeFuel_map g le n (x :: xs) ys
      simp only [List.map_cons] at ih
      simp only [h', Bool.false_eq_true, if_false, List.map_cons]
      rw [ih]

theorem sortFuel_map {α β : Type} (g : α → β) (le : β → β → Bool) :
    ∀ (fuel : ℕ) (xs : List α),
      sortFuel le fuel (xs.map g) = (sortFuel (fun a b => le (g a) (g b)) fuel xs).map g
  | 0, xs => by simp [sortFuel]
  | n + 1, [] => by simp [sortFuel]
  | n + 1, [x] => by simp [sortFuel]
  | n + 1, x :: y :: xs => by
    simp only [sortFuel, List.map_cons, List.length_map, List.length_cons]
    have e1 : (g x :: g y :: xs.map g).take ((xs.length + 1 + 1 + 1) / 2) =
        ((x :: y :: xs).take ((xs.length + 1 + 1 + 1) / 2)).map g := by
      simp [List.map_take]
    have e2 : (g x :: g y :: xs.map g).drop ((xs.length + 1 + 1 + 1) / 2) =
        ((x :: y :: xs).drop ((xs.length + 1 + 1 + 1) / 2)).map g := by
      simp [List.map_drop]
    rw [e1, e2, sortFuel_map g le n, sortFuel_map g le n]
    simp only [List.length_map]
    rw [mergeFuel_map g le]

/-! ### Fractions as atoms -/

private theorem exists_scale (n : ℤ) (d : ℕ) (hd : 0 < d) :
    ∃ c : ℤ, 0 < c ∧ n = c * ((n : ℚ) / (d : ℤ)).num ∧ (d : ℤ) = c * ((n : ℚ) / (d : ℤ)).den := by
  have hd' : ((d : ℤ)) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨c, h1, h2⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n hd'
  refine ⟨c, ?_, h1, h2⟩
  have hden : (0 : ℤ) < (((n : ℚ) / (d : ℤ)).den : ℤ) := by exact_mod_cast Rat.den_pos _
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  rw [h2] at hdpos
  exact pos_of_mul_pos_left hdpos hden.le |> fun h => by
    by_contra hc
    push_neg at hc
    have := Int.mul_nonpos_of_nonpos_of_nonneg hc hden.le
    omega

/-- The integer atom from two integer fractions is a positive multiple of the scaled plain atom. -/
theorem atomRep_frac (sn : ℤ) (sd : ℕ) (cn : ℤ) (cd : ℕ) (hsd : 0 < sd) (hcd : 0 < cd) (st : Bool) :
    AtomRep ⟨sn * (cd : ℤ), cn * (sd : ℤ), st⟩
      (RootAtom.toScaledInt ⟨(sn : ℚ) / ((sd : ℤ) : ℚ), (cn : ℚ) / ((cd : ℤ) : ℚ), st⟩) := by
  obtain ⟨c1, hc1, e1, f1⟩ := exists_scale sn sd hsd
  obtain ⟨c2, hc2, e2, f2⟩ := exists_scale cn cd hcd
  simp only [RootAtom.toScaledInt]
  generalize ((sn : ℚ) / ((sd : ℤ) : ℚ)) = q1 at e1 f1 ⊢
  generalize ((cn : ℚ) / ((cd : ℤ) : ℚ)) = q2 at e2 f2 ⊢
  refine ⟨c1 * c2, Int.mul_pos hc1 hc2, ?_, ?_, rfl⟩
  · rw [f2, e1]; ring
  · rw [f1, e2]; ring

theorem atomRep_neg {g' : RootIntAtom} {g : RootIntAtom} (h : AtomRep g' g)  :
    AtomRep ⟨-g'.slope, -g'.intercept, !g'.strict⟩ ⟨-g.slope, -g.intercept, !g.strict⟩ := by
  obtain ⟨m, hm, a, b, c⟩ := h
  exact ⟨m, hm, by simp [a], by simp [b], by simp [c]⟩

/-! ### `sortFuel` with comparators that agree on the members -/

theorem mem_mergeFuel {α : Type} (le : α → α → Bool) :
    ∀ (fuel : ℕ) (xs ys : List α) (a : α), a ∈ mergeFuel le fuel xs ys → a ∈ xs ∨ a ∈ ys
  | 0, xs, ys, a, h => by simpa [mergeFuel] using h
  | n + 1, [], ys, a, h => by simpa [mergeFuel] using h
  | n + 1, x :: xs, [], a, h => by simpa [mergeFuel] using h
  | n + 1, x :: xs, y :: ys, a, h => by
    simp only [mergeFuel] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (by simp [h])
      · rcases mem_mergeFuel le n xs (y :: ys) a h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (by simp [h])
      · rcases mem_mergeFuel le n (x :: xs) ys a h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_sortFuel {α : Type} (le : α → α → Bool) :
    ∀ (fuel : ℕ) (xs : List α) (a : α), a ∈ sortFuel le fuel xs → a ∈ xs
  | 0, xs, a, h => by simpa [sortFuel] using h
  | n + 1, [], a, h => by simpa [sortFuel] using h
  | n + 1, [x], a, h => by simpa [sortFuel] using h
  | n + 1, x :: y :: xs, a, h => by
    simp only [sortFuel] at h
    rcases mem_mergeFuel le _ _ _ a h with h | h
    · have := mem_sortFuel le n _ a h
      exact List.mem_of_mem_take this
    · have := mem_sortFuel le n _ a h
      exact List.mem_of_mem_drop this

theorem mergeFuel_congr {α : Type} (le le' : α → α → Bool) :
    ∀ (fuel : ℕ) (xs ys : List α), (∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, le a b = le' a b) →
      mergeFuel le fuel xs ys = mergeFuel le' fuel xs ys
  | 0, xs, ys, _ => by simp [mergeFuel]
  | n + 1, [], ys, _ => by simp [mergeFuel]
  | n + 1, x :: xs, [], _ => by simp [mergeFuel]
  | n + 1, x :: xs, y :: ys, h => by
    simp only [mergeFuel]
    have hxy : le x y = le' x y :=
      h x (by simp) y (by simp)
    rw [hxy]
    split
    · congr 1
      apply mergeFuel_congr
      intro a ha b hb
      apply h
      · simp at ha ⊢; tauto
      · simp at hb ⊢; tauto
    · congr 1
      apply mergeFuel_congr
      intro a ha b hb
      apply h
      · simp at ha ⊢; tauto
      · simp at hb ⊢; tauto

theorem sortFuel_congr {α : Type} (le le' : α → α → Bool) :
    ∀ (fuel : ℕ) (xs : List α), (∀ a ∈ xs, ∀ b ∈ xs, le a b = le' a b) →
      sortFuel le fuel xs = sortFuel le' fuel xs
  | 0, xs, _ => by simp [sortFuel]
  | n + 1, [], _ => by simp [sortFuel]
  | n + 1, [x], _ => by simp [sortFuel]
  | n + 1, x :: y :: xs, h => by
    simp only [sortFuel]
    set all := x :: y :: xs with hall
    set k := (all.length + 1) / 2
    have hl : ∀ a ∈ all.take k, ∀ b ∈ all.take k, le a b = le' a b :=
      fun a ha b hb => h a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
    have hr : ∀ a ∈ all.drop k, ∀ b ∈ all.drop k, le a b = le' a b :=
      fun a ha b hb => h a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb)
    rw [sortFuel_congr le le' n _ hl, sortFuel_congr le le' n _ hr]
    apply mergeFuel_congr
    intro a ha b hb
    apply h
    · rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_of_mem_take (mem_sortFuel le' n _ a ha)
      · exact List.mem_of_mem_drop (mem_sortFuel le' n _ a ha)
    · rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_of_mem_take (mem_sortFuel le' n _ b hb)
      · exact List.mem_of_mem_drop (mem_sortFuel le' n _ b hb)

/-! ### Coefficients, values and threshold atoms from integer data -/

/-- Numerator (with the index applied) and denominator of a coefficient. -/
def cnd (c : Coeff) (env : List ℤ) : ℤ × ℕ := (c.factor.num * c.index.eval env, c.factor.den)

theorem cnd_den_pos (c : Coeff) (env : List ℤ) : 0 < (cnd c env).2 := c.factor.den_pos

theorem cnd_eval (c : Coeff) (env : List ℤ) :
    c.eval env = ((cnd c env).1 : ℚ) / (((cnd c env).2 : ℕ) : ℚ) := by
  have hd : (c.factor.den : ℚ) ≠ 0 := by exact_mod_cast c.factor.den_pos.ne'
  unfold Coeff.eval cnd
  simp only
  push_cast
  conv_lhs => rw [← Rat.num_div_den c.factor]
  field_simp

/-- `intercept + slope * x^(±1)` at the point `x`, as an integer fraction.  At `x = 0` the plain
`x⁻¹` is `0`, so the value is the intercept. -/
def valQ (a : Affine) (env : List ℤ) (x : Pt) : ℤ × ℕ :=
  let i := cnd a.intercept env
  let s := cnd a.slope env
  match a.coord with
  | .physical => (i.1 * (s.2 : ℤ) * (x.den : ℤ) + s.1 * (i.2 : ℤ) * x.num, i.2 * s.2 * x.den)
  | .reciprocal =>
    if x.num = 0 then (i.1, i.2)
    else
      let n := i.1 * (s.2 : ℤ) * x.num + s.1 * (i.2 : ℤ) * (x.den : ℤ)
      (if 0 < x.num then n else -n, i.2 * s.2 * x.num.natAbs)

theorem valQ_spec (a : Affine) (env : List ℤ) (x : Pt) (hx : x.Ok) :
    0 < (valQ a env x).2 ∧
      GExpr.HeadCompile.affineQ a env x.toRat = ((valQ a env x).1 : ℚ) / (((valQ a env x).2 : ℕ) : ℚ) := by
  have hi := cnd_den_pos a.intercept env
  have hs := cnd_den_pos a.slope env
  have hxd : 0 < x.den := hx
  have hiq : (0 : ℚ) < (cnd a.intercept env).2 := by exact_mod_cast hi
  have hsq : (0 : ℚ) < (cnd a.slope env).2 := by exact_mod_cast hs
  have hxdq : (0 : ℚ) < x.den := by exact_mod_cast hxd
  unfold GExpr.HeadCompile.affineQ valQ
  rw [cnd_eval a.intercept env, cnd_eval a.slope env]
  cases a.coord
  · refine ⟨Nat.mul_pos (Nat.mul_pos hi hs) hxd, ?_⟩
    simp only
    unfold Pt.toRat
    push_cast
    field_simp
  · simp only
    by_cases h0 : x.num = 0
    · rw [if_pos h0]
      refine ⟨hi, ?_⟩
      simp [Pt.toRat, h0]
    · rw [if_neg h0]
      simp only
      have hxn : (x.num : ℚ) ≠ 0 := by exact_mod_cast h0
      have hxa : 0 < x.num.natAbs := Int.natAbs_pos.mpr h0
      refine ⟨Nat.mul_pos (Nat.mul_pos hi hs) hxa, ?_⟩
      have hinv : x.toRat⁻¹ = (x.den : ℚ) / (x.num : ℚ) := by unfold Pt.toRat; rw [inv_div]
      rw [hinv]
      by_cases hp : 0 < x.num
      · rw [if_pos hp]
        have hna : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
          have h : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg hp.le
          have := congrArg (fun z : ℤ => (z : ℚ)) h
          simpa using this
        push_cast
        rw [hna]
        field_simp
      · rw [if_neg hp]
        have hna : ((x.num.natAbs : ℕ) : ℚ) = -(x.num : ℚ) := by
          have h : ((x.num.natAbs : ℕ) : ℤ) = -x.num := Int.ofNat_natAbs_of_nonpos (by omega)
          have := congrArg (fun z : ℤ => (z : ℚ)) h
          simpa using this
        push_cast
        rw [hna]
        have hxn' : -(x.num : ℚ) ≠ 0 := neg_ne_zero.mpr hxn
        field_simp

def floorAtI (a : Affine) (env : List ℤ) (x : Pt) : ℤ :=
  (valQ a env x).1 / (((valQ a env x).2 : ℕ) : ℤ)

theorem floorAtI_eq (a : Affine) (env : List ℤ) (x : Pt) (hx : x.Ok) :
    ⌊GExpr.HeadCompile.affineQ a env x.toRat⌋ = floorAtI a env x := by
  rw [(valQ_spec a env x hx).2]
  exact Rat.floor_intCast_div_natCast _ _

/-- The threshold atom `a(x) ≥ k` (weak) from integer data. -/
def thrI (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool) : RootIntAtom :=
  let i := cnd a.intercept env
  let s := cnd a.slope env
  match a.coord with
  | .physical => ⟨s.1 * (i.2 : ℤ), (i.1 - k * (i.2 : ℤ)) * (s.2 : ℤ), strict⟩
  | .reciprocal => ⟨(i.1 - k * (i.2 : ℤ)) * (s.2 : ℤ), s.1 * (i.2 : ℤ), strict⟩

def negI (g : RootIntAtom) : RootIntAtom := ⟨-g.slope, -g.intercept, !g.strict⟩

theorem thrI_rep (a : Affine) (env : List ℤ) (k : ℤ) (strict : Bool) :
    AtomRep (thrI a env k strict) (a.threshold env k strict).toScaledInt := by
  have hi := cnd_den_pos a.intercept env
  have hs := cnd_den_pos a.slope env
  have e1 : a.slope.eval env = ((cnd a.slope env).1 : ℚ) / (((cnd a.slope env).2 : ℤ) : ℚ) := by
    rw [cnd_eval]; simp
  have e2 : a.intercept.eval env - (k : ℚ) =
      (((cnd a.intercept env).1 - k * ((cnd a.intercept env).2 : ℤ) : ℤ) : ℚ) /
        ((((cnd a.intercept env).2 : ℕ) : ℤ) : ℚ) := by
    have hiq : (((cnd a.intercept env).2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hi.ne'
    rw [cnd_eval]
    push_cast
    field_simp
  have e3 : a.intercept.eval env = ((cnd a.intercept env).1 : ℚ) / (((cnd a.intercept env).2 : ℤ) : ℚ) := by
    rw [cnd_eval]; simp
  unfold Affine.threshold thrI
  cases hc : a.coord
  · simp only
    rw [e1, e2]
    exact atomRep_frac _ _ _ _ hs hi strict
  · simp only
    rw [e1, e2]
    exact atomRep_frac _ _ _ _ hi hs strict

theorem toScaledInt_neg (g : RootAtom) :
    (negateAtom g).toScaledInt = ⟨-g.toScaledInt.slope, -g.toScaledInt.intercept, !g.strict⟩ := by
  simp [negateAtom, RootAtom.toScaledInt]

theorem negI_rep {g' g : RootIntAtom} (h : AtomRep g' g) (h2 : AtomRep g' g) : AtomRep (negI g') ⟨-g.slope, -g.intercept, !g.strict⟩ :=
  atomRep_neg h

/-! ### Floor runs -/

def floorRunsRaw (env : List ℤ) (lo hi : Pt) (a : Affine) : List (R ℤ) :=
  (GExpr.indices (Min.min (floorAtI a env lo) (floorAtI a env hi))
      (Max.max (floorAtI a env lo) (floorAtI a env hi))).flatMap fun k =>
    clippedI lo hi [thrI a env k false, negI (thrI a env (k + 1) false)] k

def floorRunsI (env : List ℤ) (lo hi : Pt) (a : Affine) : List (R ℤ) :=
  sortFuel (fun x y => x.lo.le y.lo) (floorRunsRaw env lo hi a).length (floorRunsRaw env lo hi a)

theorem floorRunsRaw_ok (env : List ℤ) (lo hi : Pt) (a : Affine) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ r ∈ floorRunsRaw env lo hi a, r.Ok := by
  intro r hr
  unfold floorRunsRaw at hr
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hr
  exact clippedI_ok lo hi hl hh _ _ r hk

theorem floorRunsRaw_toRun (env : List ℤ) (lo hi : Pt) (a : Affine) (hl : lo.Ok) (hh : hi.Ok) :
    (floorRunsRaw env lo hi a).map R.toRun =
      (GExpr.indices (Min.min (floorAtI a env lo) (floorAtI a env hi))
        (Max.max (floorAtI a env lo) (floorAtI a env hi))).flatMap fun k =>
        GExpr.HeadCompile.clipped lo.toRat hi.toRat
          [a.threshold env k false, negateAtom (a.threshold env (k + 1) false)] k := by
  unfold floorRunsRaw
  rw [List.map_flatMap]
  congr 1
  funext k
  apply clippedI_toRun lo hi hl hh
  have h1 := thrI_rep a env k false
  have h2 := atomRep_neg (thrI_rep a env (k + 1) false)
  simp only [List.map_cons, List.map_nil]
  refine AtomsRep.cons h1 (AtomsRep.cons ?_ AtomsRep.nil)
  rw [toScaledInt_neg]
  exact h2

theorem floorRunsI_toRun (env : List ℤ) (lo hi : Pt) (a : Affine) (hl : lo.Ok) (hh : hi.Ok)
    :
    (floorRunsI env lo hi a).map R.toRun =
      GExpr.HeadCompile.Kernel.floorRuns env lo.toRat hi.toRat a := by
  unfold GExpr.HeadCompile.Kernel.floorRuns
  simp only
  rw [floorAtI_eq a env lo hl, floorAtI_eq a env hi hh]
  have hraw := floorRunsRaw_toRun env lo hi a hl hh
  have hok := floorRunsRaw_ok env lo hi a hl hh
  unfold floorRunsI
  rw [← hraw]
  have hcongr := sortFuel_congr (fun x y : R ℤ => x.lo.le y.lo)
    (fun x y : R ℤ => decide ((R.toRun x).lower ≤ (R.toRun y).lower))
    (floorRunsRaw env lo hi a).length (floorRunsRaw env lo hi a) (by
      intro x hx y hy
      have hxo := hok x hx
      have hyo := hok y hy
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact Pt.le_iff hxo.1 hyo.1)
  rw [hcongr, List.length_map]
  exact (sortFuel_map R.toRun (fun a b : Run ℤ => decide (a.lower ≤ b.lower)) _ _).symm

theorem floorRunsI_ok (env : List ℤ) (lo hi : Pt) (a : Affine) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ r ∈ floorRunsI env lo hi a, r.Ok := by
  intro r hr
  unfold floorRunsI at hr
  exact floorRunsRaw_ok env lo hi a hl hh r (mem_sortFuel _ _ _ r hr)

/-! ### Integer expressions -/

def integerRunsI (env : List ℤ) (lo hi : Pt) : IExpr → List (R ℤ)
  | .coefficient c => single lo hi (c.eval env)
  | .floor a => floorRunsI env lo hi a
  | .add a b => overlay (· + ·) (integerRunsI env lo hi a) (integerRunsI env lo hi b)
  | .neg a => (integerRunsI env lo hi a).map fun r => ⟨r.lo, r.hi, -r.val⟩
  | .mul a b => overlay (· * ·) (integerRunsI env lo hi a) (integerRunsI env lo hi b)
  | .mod a m => (integerRunsI env lo hi a).map fun r => ⟨r.lo, r.hi, r.val % (m : ℤ)⟩

theorem integerRunsI_ok (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ (e : IExpr), ∀ r ∈ integerRunsI env lo hi e, r.Ok
  | .coefficient c => single_ok lo hi _ hl hh
  | .floor a => floorRunsI_ok env lo hi a hl hh
  | .add a b => overlay_ok _ _ _ (integerRunsI_ok env lo hi hl hh a) (integerRunsI_ok env lo hi hl hh b)
  | .neg a => by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact integerRunsI_ok env lo hi hl hh a x hx
  | .mul a b => overlay_ok _ _ _ (integerRunsI_ok env lo hi hl hh a) (integerRunsI_ok env lo hi hl hh b)
  | .mod a m => by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact integerRunsI_ok env lo hi hl hh a x hx

theorem integerRunsI_toRun (env : List ℤ) (lo hi : Pt) (hl : lo.Ok) (hh : hi.Ok) :
    ∀ (e : IExpr), (integerRunsI env lo hi e).map R.toRun =
      GExpr.HeadCompile.Kernel.integerRuns env lo.toRat hi.toRat e
  | .coefficient c => by
    simp only [integerRunsI, GExpr.HeadCompile.Kernel.integerRuns]
    exact single_toRun lo hi _ hl hh
  | .floor a => by
    simp only [integerRunsI, GExpr.HeadCompile.Kernel.integerRuns]
    exact floorRunsI_toRun env lo hi a hl hh
  | .add a b => by
    simp only [integerRunsI, GExpr.HeadCompile.Kernel.integerRuns]
    rw [overlay_toRun _ _ _ (integerRunsI_ok env lo hi hl hh a) (integerRunsI_ok env lo hi hl hh b),
      integerRunsI_toRun env lo hi hl hh a, integerRunsI_toRun env lo hi hl hh b]
  | .neg a => by
    simp only [integerRunsI, GExpr.HeadCompile.Kernel.integerRuns]
    rw [← integerRunsI_toRun env lo hi hl hh a, List.map_map, List.map_map]
    rfl
  | .mul a b => by
    simp only [integerRunsI, GExpr.HeadCompile.Kernel.integerRuns]
    rw [overlay_toRun _ _ _ (integerRunsI_ok env lo hi hl hh a) (integerRunsI_ok env lo hi hl hh b),
      integerRunsI_toRun env lo hi hl hh a, integerRunsI_toRun env lo hi hl hh b]
  | .mod a m => by
    simp only [integerRunsI, GExpr.HeadCompile.Kernel.integerRuns]
    rw [← integerRunsI_toRun env lo hi hl hh a, List.map_map, List.map_map]
    rfl

end CatalanCore.Uniform.Content.Generic.UR.IntEval
