module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntHead
public import CatalanCore.Linalg.PackedMatrix

/-! # Integer evaluator: constant-run lemmas (shared, no construction type)

When every guard, floor and coefficient of a window is one run on the whole window `[lo, hi]`,
the integer run algebra collapses: `single` is a one-run list, `overlay` of two one-run lists is a
one-run list, and `compileAtI` of a node is the one-run list of its parts.  These lemmas are
generic; a construction type's shared-lookup evaluator uses them to read per-window tables once.

Also here: `single1`/`optAll` (a read that succeeds exactly on one-run lists), the CPS forcing
functions (the `lownerForceRead` pattern: a shared value is normalised once and then
substituted, `force…_eq` says it is the identity), and `firstIdx` (index form of `List.find?`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-! ### Point equality and single-run reads -/

def ptEq (a b : Pt) : Bool := a.num == b.num && a.den == b.den

theorem ptEq_iff (a b : Pt) : ptEq a b = true ↔ a = b := by
  cases a; cases b; simp [ptEq]

/-- The value of a run list that is exactly one run on `[lo, hi]`. -/
def single1 {α : Type} (lo hi : Pt) : List (R α) → Option α
  | [r] => if ptEq r.lo lo && ptEq r.hi hi then some r.val else none
  | _ => none

theorem single1_spec {α : Type} {lo hi : Pt} {rs : List (R α)} {v : α}
    (h : single1 lo hi rs = some v) : rs = [⟨lo, hi, v⟩] := by
  rcases rs with _ | ⟨r, _ | ⟨r2, rs⟩⟩
  · simp [single1] at h
  · simp only [single1] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, ptEq_iff] at hc
      obtain ⟨h1, h2⟩ := hc
      cases r
      simp only [Option.some.injEq] at h
      simp only at h1 h2 h
      subst h1 h2 h
      rfl
  · simp [single1] at h

def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: xs => (optAll xs).map (a :: ·)

theorem optAll_map_spec {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (ys : List β), optAll (L.map f) = some ys →
      ys.length = L.length ∧ ∀ (i : ℕ) (h : i < L.length) (h' : i < ys.length),
        f L[i] = some ys[i]
  | [], ys, h => by
    simp only [List.map_nil, optAll, Option.some.injEq] at h
    subst h; simp
  | a :: L, ys, h => by
    simp only [List.map_cons] at h
    cases hf : f a with
    | none => simp [hf, optAll] at h
    | some y =>
      rw [hf] at h
      simp only [optAll] at h
      cases ho : optAll (L.map f) with
      | none => simp [ho] at h
      | some ys' =>
        simp only [ho, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hi⟩ := optAll_map_spec f L ys' ho
        refine ⟨by simp [hl], ?_⟩
        intro i hi1 hi2
        cases i with
        | zero => simpa using hf
        | succ i => exact hi i (by simpa using hi1) (by simpa using hi2)

/-- A Boolean test of consecutive pairs. -/
def adjAll {α : Type} (p : α → α → Bool) : List α → Bool
  | a :: b :: rest => p a b && adjAll p (b :: rest)
  | _ => true

/-! ### Constant runs -/

theorem Pt.lt_self (a : Pt) : a.lt a = false := by
  simp [Pt.lt]

theorem Pt.max_self (a : Pt) : a.max a = a := by
  unfold Pt.max; split <;> rfl

theorem Pt.min_self (a : Pt) : a.min a = a := by
  unfold Pt.min; split <;> rfl

theorem Pt.eq_self (a : Pt) : a.eq a = true := by
  simp [Pt.eq]

theorem single_of_lt {α : Type} {lo hi : Pt} (h : lo.lt hi = true) (v : α) :
    single lo hi v = [⟨lo, hi, v⟩] := by
  unfold single; simp [h]

theorem overlay_single_single {α β γ : Type} (f : α → β → γ) {lo hi : Pt} (h : lo.lt hi = true)
    (a : α) (b : β) : overlay f [⟨lo, hi, a⟩] [⟨lo, hi, b⟩] = [⟨lo, hi, f a b⟩] := by
  simp only [overlay, sweepOne, overlap, Pt.max_self, Pt.min_self, h, ite_true, Pt.lt_self,
    Pt.eq_self, Bool.false_eq_true, ite_false, List.append_nil]

theorem integerRunsI_coefficient_const (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true)
    (c : ICoeff) : integerRunsI env lo hi (.coefficient c) = [⟨lo, hi, c.eval env⟩] := by
  simp only [integerRunsI]; exact single_of_lt h _

theorem integerRunsI_add_const (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true) (a b : IExpr)
    (x y : ℤ) (ha : integerRunsI env lo hi a = [⟨lo, hi, x⟩])
    (hb : integerRunsI env lo hi b = [⟨lo, hi, y⟩]) :
    integerRunsI env lo hi (.add a b) = [⟨lo, hi, x + y⟩] := by
  simp only [integerRunsI]; rw [ha, hb]; exact overlay_single_single _ h _ _

theorem integerRunsI_mul_const (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true) (a b : IExpr)
    (x y : ℤ) (ha : integerRunsI env lo hi a = [⟨lo, hi, x⟩])
    (hb : integerRunsI env lo hi b = [⟨lo, hi, y⟩]) :
    integerRunsI env lo hi (.mul a b) = [⟨lo, hi, x * y⟩] := by
  simp only [integerRunsI]; rw [ha, hb]; exact overlay_single_single _ h _ _

theorem integerRunsI_neg_const (env : List ℤ) (lo hi : Pt) (a : IExpr) (x : ℤ)
    (ha : integerRunsI env lo hi a = [⟨lo, hi, x⟩]) :
    integerRunsI env lo hi (.neg a) = [⟨lo, hi, -x⟩] := by
  simp only [integerRunsI]; rw [ha]; rfl

theorem guardRunsI_and_const (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true) (g g' : Guard)
    (x y : Bool) (hg : guardRunsI env lo hi g = [⟨lo, hi, x⟩])
    (hg' : guardRunsI env lo hi g' = [⟨lo, hi, y⟩]) :
    guardRunsI env lo hi (.and g g') = [⟨lo, hi, x && y⟩] := by
  simp only [guardRunsI]; rw [hg, hg']; exact overlay_single_single _ h _ _

theorem guardRunsI_integer_const (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true)
    (a b : IExpr) (x y : ℤ) (strict : Bool) (ha : integerRunsI env lo hi a = [⟨lo, hi, x⟩])
    (hb : integerRunsI env lo hi b = [⟨lo, hi, y⟩]) :
    guardRunsI env lo hi (.integer a b strict) =
      [⟨lo, hi, if strict then decide (x < y) else decide (x ≤ y)⟩] := by
  simp only [guardRunsI]; rw [ha, hb]; exact overlay_single_single _ h _ _

theorem compileAtI_choose_const (D : ℕ) (env : List ℤ) (lo hi : Pt) (g : Guard) (x y : GExpr)
    (b : Bool) (hg : guardRunsI env lo hi g = [⟨lo, hi, b⟩]) :
    compileAtI D env lo hi (.choose g x y) =
      if b then compileAtI D env lo hi x else compileAtI D env lo hi y := by
  rw [compileAtI, hg]
  cases b <;> simp [flatMapO]

theorem compileAtI_affine_const (D : ℕ) (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true)
    (a b o : Coeff) (u v : ℤ) (hu : cD D a env = some u) (hv : cD D b env = some v) :
    compileAtI D env lo hi (.affine a b o) = some [⟨lo, hi, (u, v)⟩] := by
  rw [compileAtI, hu, hv]
  simp [single_of_lt h]

theorem compileAtI_add_const (D : ℕ) (env : List ℤ) {lo hi : Pt} (h : lo.lt hi = true)
    (a b : GExpr) (x y : F) (ha : compileAtI D env lo hi a = some [⟨lo, hi, x⟩])
    (hb : compileAtI D env lo hi b = some [⟨lo, hi, y⟩]) :
    compileAtI D env lo hi (.add a b) = some [⟨lo, hi, addF x y⟩] := by
  rw [compileAtI, ha, hb]
  simp [overlay_single_single _ h]

theorem compileAtI_scale_const (D : ℕ) (env : List ℤ) (lo hi : Pt) (c : ℚ) (a : GExpr) (x y : F)
    (ha : compileAtI D env lo hi a = some [⟨lo, hi, x⟩]) (hs : scaleF c x = some y) :
    compileAtI D env lo hi (.scale c a) = some [⟨lo, hi, y⟩] := by
  rw [compileAtI, ha]
  simp [flatMapO, hs]

theorem compileAtI_residue_const (D : ℕ) (env : List ℤ) (lo hi : Pt) (a : ReciprocalAffine)
    (fl : ℤ) (u ic : ℤ) (hf : floorRunsI env lo hi a.toAffine = [⟨lo, hi, fl⟩])
    (hu : cD D a.slope env = some u) (hic : cD D a.intercept env = some ic) :
    compileAtI D env lo hi (.residue a) = some [⟨lo, hi, (u, ic - fl * (D : ℤ))⟩] := by
  rw [compileAtI, hu, hic]
  simp [hf]

/-! ### CPS forcing -/

def forceZ {β : Type} (i : ℤ) (k : ℤ → β) : β :=
  match i with
  | .ofNat n => CatalanCore.Linalg.PackedMatrix.forceNat n (fun v => k (.ofNat v))
  | .negSucc n => CatalanCore.Linalg.PackedMatrix.forceNat n (fun v => k (.negSucc v))

def forceF {β : Type} (f : F) (k : F → β) : β :=
  forceZ f.1 fun a => forceZ f.2 fun b => k (a, b)

def forceFs {β : Type} : List F → (List F → β) → β
  | [], k => k []
  | f :: fs, k => forceF f fun f' => forceFs fs fun fs' => k (f' :: fs')

def forceBs {β : Type} : List Bool → (List Bool → β) → β
  | [], k => k []
  | b :: bs, k => (match b with
      | true => forceBs bs fun bs' => k (true :: bs')
      | false => forceBs bs fun bs' => k (false :: bs'))

theorem forceZ_eq {β : Type} (i : ℤ) (k : ℤ → β) : forceZ i k = k i := by
  cases i <;> simp [forceZ, CatalanCore.Linalg.PackedMatrix.forceNat_eq]

theorem forceF_eq {β : Type} (f : F) (k : F → β) : forceF f k = k f := by
  simp [forceF, forceZ_eq]

theorem forceFs_eq {β : Type} (fs : List F) (k : List F → β) : forceFs fs k = k fs := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih => simp [forceFs, forceF_eq, ih]

theorem forceBs_eq {β : Type} (bs : List Bool) (k : List Bool → β) : forceBs bs k = k bs := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [forceBs, ih]

/-! ### First index -/

def firstIdx {α : Type} (p : α → Bool) : List α → Option ℕ
  | [] => none
  | a :: as => if p a then some 0 else (firstIdx p as).map (· + 1)

theorem find?_eq_firstIdx {α : Type} (p : α → Bool) (L : List α) (d0 : α) :
    L.find? p = (firstIdx p L).map (fun i => L.getD i d0) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    by_cases h : p a = true
    · simp [firstIdx, h]
    · simp only [List.find?_cons, firstIdx, h, Bool.false_eq_true, ite_false]
      have h' : ¬ p a = true := h
      simp only [ih, Option.map_map]
      cases firstIdx p as <;> simp [Function.comp_def]

end CatalanCore.Uniform.Content.Generic.UR.IntEval
