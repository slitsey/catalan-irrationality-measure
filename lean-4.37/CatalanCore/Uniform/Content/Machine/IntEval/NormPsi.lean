module

public import CatalanCore.Uniform.Content.Machine.IntEval.NormMerge
import all CatalanCore.Uniform.Content.Generic.UR.ClosedExpr

/-! # Fast ClosedExpr normalisation, N1: keyed atoms and the psi reduction

Keys are Nat pairs `a / d` compared by cross multiplication (`Nat.ble`, `Nat.beq`), as in IntPoint.
`normPsiF` replaces `normPsi`: each atom is reduced into `(0, 1]` by the Nat loop `redN` (the same
loop as `reducePsi`, on numerators), the rational part of the shifts is summed per distinct
`(key, shift count)` (`Hs`), and the atoms are sorted and merged by key.  The output is a list with
distinct keys, in key order.  Equality with `normPsi` is equality of value and well-formedness
(`normPsiF_eval`, `normPsiF_pos`), not of the list, since `normPsi` keeps insertion order.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm

open CatalanCore.Uniform.Content.Generic.Eval (psiR)

/-! ## Keyed atoms -/

/-- An atom with key `a / d` (not normalised) and coefficient `c`. -/
structure Atom where
  a : ℕ
  d : ℕ
  c : ℚ

def Atom.key (t : Atom) : ℚ := (t.a : ℚ) / (t.d : ℚ)

/-- Equal keys, by cross multiplication; positive denominators are part of the test. -/
def Atom.same (x y : Atom) : Bool :=
  Nat.beq (x.a * y.d) (y.a * x.d) && decide (0 < x.d) && decide (0 < y.d)

def Atom.le (x y : Atom) : Bool := Nat.ble (x.a * y.d) (y.a * x.d)

def Atom.setc (t : Atom) (x : ℚ) : Atom := { t with c := x }

def Atom.out (t : Atom) : ℚ × ℚ := (t.key, t.c)

def Atom.Pos (t : Atom) : Prop := 0 < t.a ∧ 0 < t.d

theorem Atom.same_key {x y : Atom} (h : Atom.same x y = true) : x.key = y.key := by
  simp only [Atom.same, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' : x.a * y.d = y.a * x.d := Nat.eq_of_beq_eq_true h1
  have h2' : 0 < x.d := of_decide_eq_true h2
  have h3' : 0 < y.d := of_decide_eq_true h3
  unfold Atom.key
  have hx : (x.d : ℚ) ≠ 0 := by exact_mod_cast h2'.ne'
  have hy : (y.d : ℚ) ≠ 0 := by exact_mod_cast h3'.ne'
  rw [div_eq_div_iff hx hy]
  exact_mod_cast h1'

theorem Atom.key_pos {t : Atom} (h : t.Pos) : 0 < t.key :=
  div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

/-- Sort by key, merge equal keys. -/
def mergeAtoms (xs : List Atom) : List Atom :=
  sortMerge Atom.le Atom.same Atom.c Atom.setc xs

theorem mergeAtoms_wsum (f : ℚ → ℝ) (xs : List Atom) :
    wsum Atom.c (fun t => f t.key) (mergeAtoms xs) = wsum Atom.c (fun t => f t.key) xs :=
  sortMerge_wsum (le := Atom.le) (same := Atom.same) (cf := Atom.c) (setc := Atom.setc)
    (fun t => f t.key) (fun e h hs => by rw [Atom.same_key hs])
    (fun _ _ => rfl) (fun _ _ => rfl) xs

theorem mergeAtoms_all (P : Atom → Prop) (hP : ∀ t x, P t → P (Atom.setc t x)) (xs : List Atom)
    (h : ∀ t ∈ xs, P t) : ∀ t ∈ mergeAtoms xs, P t :=
  sortMerge_all (le := Atom.le) (same := Atom.same) (cf := Atom.c) (setc := Atom.setc) P hP xs h

theorem evalTerms_out (f : ℚ → ℝ) (ts : List Atom) :
    ClosedExpr.evalTerms f (ts.map Atom.out) = wsum Atom.c (fun t => f t.key) ts := by
  induction ts with
  | nil => simp [ClosedExpr.evalTerms, wsum]
  | cons t ts ih =>
    simp only [ClosedExpr.evalTerms, wsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; rfl

/-! ## Keyed lists with rational keys (psi1, logGamma) -/

def Atom.ofRat (t : ℚ × ℚ) : Atom := ⟨t.1.num.toNat, t.1.den, t.2⟩

theorem Atom.ofRat_key {t : ℚ × ℚ} (h : 0 < t.1) : (Atom.ofRat t).key = t.1 := by
  unfold Atom.ofRat Atom.key
  have hn : 0 ≤ t.1.num := (Rat.num_pos.mpr h).le
  have : (((t.1.num.toNat : ℕ) : ℚ)) = (t.1.num : ℚ) := by
    have h2 : ((t.1.num.toNat : ℕ) : ℤ) = t.1.num := Int.toNat_of_nonneg hn
    have h3 : (((t.1.num.toNat : ℕ) : ℤ) : ℚ) = (t.1.num : ℚ) := by rw [h2]
    rwa [Int.cast_natCast] at h3
  simp only
  rw [this]
  exact Rat.num_div_den t.1

theorem Atom.ofRat_pos {t : ℚ × ℚ} (h : 0 < t.1) : (Atom.ofRat t).Pos := by
  refine ⟨?_, t.1.den_pos⟩
  have := Rat.num_pos.mpr h
  simp only [Atom.ofRat]
  omega

theorem wsum_ofRat (f : ℚ → ℝ) (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    wsum Atom.c (fun t => f t.key) (xs.map Atom.ofRat) = ClosedExpr.evalTerms f xs := by
  induction xs with
  | nil => simp [ClosedExpr.evalTerms, wsum]
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have ih' := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [ClosedExpr.evalTerms, wsum, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', Atom.ofRat_key ht]
    rfl

/-- Merge a keyed list with positive rational keys. -/
def mergeQ (xs : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (mergeAtoms (xs.map Atom.ofRat)).map Atom.out

theorem mergeQ_eval (f : ℚ → ℝ) (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ClosedExpr.evalTerms f (mergeQ xs) = ClosedExpr.evalTerms f xs := by
  unfold mergeQ
  rw [evalTerms_out, mergeAtoms_wsum, wsum_ofRat f xs h]

theorem mergeQ_pos (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ∀ t ∈ mergeQ xs, 0 < t.1 := by
  intro t ht
  unfold mergeQ at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have hall := mergeAtoms_all Atom.Pos (fun _ _ hp => hp) (xs.map Atom.ofRat) (by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact Atom.ofRat_pos (h v hv)) s hs
  exact Atom.key_pos hall

/-! ## Logarithm atoms (keys are naturals) -/

def mergeN (xs : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  (mergeAtoms (xs.map fun t => (⟨t.1, 1, t.2⟩ : Atom))).map fun t => (t.a, t.c)

theorem mergeN_eval (xs : List (ℕ × ℚ)) :
    ClosedExpr.evalTerms (fun n : ℕ => Real.log (n : ℝ)) (mergeN xs) =
      ClosedExpr.evalTerms (fun n : ℕ => Real.log (n : ℝ)) xs := by
  let f : ℚ → ℝ := fun q => Real.log (q : ℝ)
  have hin : wsum Atom.c (fun t => f t.key) (xs.map fun t => (⟨t.1, 1, t.2⟩ : Atom)) =
      ClosedExpr.evalTerms (fun n : ℕ => Real.log (n : ℝ)) xs := by
    induction xs with
    | nil => simp [ClosedExpr.evalTerms, wsum]
    | cons t ts ih =>
      simp only [ClosedExpr.evalTerms, wsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      simp [f, Atom.key]
  have hd : ∀ t ∈ mergeAtoms (xs.map fun t => (⟨t.1, 1, t.2⟩ : Atom)), t.d = 1 :=
    mergeAtoms_all (fun t => t.d = 1) (fun _ _ ht => ht) _ (by
      intro u hu
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
      rfl)
  have hout : ClosedExpr.evalTerms (fun n : ℕ => Real.log (n : ℝ)) (mergeN xs) =
      wsum Atom.c (fun t => f t.key)
        (mergeAtoms (xs.map fun t => (⟨t.1, 1, t.2⟩ : Atom))) := by
    unfold mergeN
    generalize mergeAtoms (xs.map fun t => (⟨t.1, 1, t.2⟩ : Atom)) = ys at hd
    induction ys with
    | nil => simp [ClosedExpr.evalTerms, wsum]
    | cons t ts ih =>
      have ht := hd t List.mem_cons_self
      have ih' := ih (fun s hs => hd s (List.mem_cons_of_mem _ hs))
      simp only [ClosedExpr.evalTerms, wsum, List.map_cons, List.sum_cons] at ih' ⊢
      rw [ih']
      simp [f, Atom.key, ht]
  rw [hout, mergeAtoms_wsum, hin]

theorem mergeN_pos (xs : List (ℕ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ∀ t ∈ mergeN xs, 0 < t.1 := by
  intro t ht
  unfold mergeN at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have hall := mergeAtoms_all (fun t => 0 < t.a) (fun _ _ hp => hp)
    (xs.map fun t => (⟨t.1, 1, t.2⟩ : Atom)) (by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact h v hv) s hs
  exact hall

/-! ## The psi reduction -/

/-- `a / d` reduced by integer shifts into `(0, 1]`: the numerator and the number of shifts. -/
def redN : ℕ → ℕ → ℕ → ℕ × ℕ
  | a, _, 0 => (a, 0)
  | a, d, f + 1 =>
    if d < a then
      let r := redN (a - d) d f
      (r.1, r.2 + 1)
    else (a, 0)

/-- The rational part of `m` shifts onto the key `k`: `1/k + 1/(k+1) + ... + 1/(k+m-1)`. -/
def Hs (k : ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => Hs k m + 1 / (k + (m : ℚ))

theorem redN_inv (d : ℕ) (f a : ℕ) : (redN a d f).1 + (redN a d f).2 * d = a := by
  induction f generalizing a with
  | zero => simp [redN]
  | succ f ih =>
    by_cases h : d < a
    · have := ih (a - d)
      simp only [redN, if_pos h]
      rw [Nat.add_mul, one_mul]
      omega
    · simp [redN, h]

theorem redN_pos (d : ℕ) (f a : ℕ) (ha : 0 < a) : 0 < (redN a d f).1 := by
  induction f generalizing a with
  | zero => simpa [redN] using ha
  | succ f ih =>
    by_cases h : d < a
    · simp only [redN, if_pos h]
      exact ih (a - d) (by omega)
    · simpa [redN, h] using ha

theorem reducePsi_redN {d : ℕ} (hd : 0 < d) (f a : ℕ) :
    ClosedExpr.reducePsi ((a : ℚ) / d) f =
      (((redN a d f).1 : ℚ) / d, Hs (((redN a d f).1 : ℚ) / d) (redN a d f).2) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  induction f generalizing a with
  | zero => simp [ClosedExpr.reducePsi, redN, Hs]
  | succ f ih =>
    by_cases h : d < a
    · have h1 : 1 < (a : ℚ) / d := by
        rw [one_lt_div (by exact_mod_cast hd)]
        exact_mod_cast h
      have hs : (a : ℚ) / d - 1 = ((a - d : ℕ) : ℚ) / d := by
        rw [Nat.cast_sub h.le]
        field_simp
      have hinv := redN_inv d f (a - d)
      have hinvq : (((redN (a - d) d f).1 : ℚ)) + ((redN (a - d) d f).2 : ℚ) * d =
          ((a - d : ℕ) : ℚ) := by exact_mod_cast hinv
      rw [ClosedExpr.reducePsi, if_pos h1]
      simp only
      rw [hs, ih (a - d)]
      simp only [redN, if_pos h, Hs]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      congr 1
      rw [← hinvq]
      field_simp
    · have h1 : ¬ (1 < (a : ℚ) / d) := by
        rw [not_lt, div_le_one (by exact_mod_cast hd)]
        exact_mod_cast not_lt.mp h
      rw [ClosedExpr.reducePsi, if_neg h1]
      simp [redN, h, Hs]

/-- A psi atom after reduction: key `a/d`, shift count `m`, coefficient `c`. -/
structure PAtom where
  a : ℕ
  d : ℕ
  m : ℕ
  c : ℚ

def PAtom.key (p : PAtom) : ℚ := (p.a : ℚ) / (p.d : ℚ)

def PAtom.h (p : PAtom) : ℚ := Hs p.key p.m

def PAtom.same (x y : PAtom) : Bool :=
  Nat.beq (x.a * y.d) (y.a * x.d) && Nat.beq x.m y.m && decide (0 < x.d) && decide (0 < y.d)

def PAtom.le (x y : PAtom) : Bool :=
  decide (x.a * y.d < y.a * x.d) || (Nat.beq (x.a * y.d) (y.a * x.d) && Nat.ble x.m y.m)

def PAtom.setc (p : PAtom) (x : ℚ) : PAtom := { p with c := x }

def PAtom.toAtom (p : PAtom) : Atom := ⟨p.a, p.d, p.c⟩

def PAtom.Pos (p : PAtom) : Prop := 0 < p.a ∧ 0 < p.d

theorem PAtom.same_key_m {x y : PAtom} (h : PAtom.same x y = true) :
    x.key = y.key ∧ x.m = y.m := by
  simp only [PAtom.same, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, hm⟩, h2⟩, h3⟩ := h
  have h1' : x.a * y.d = y.a * x.d := Nat.eq_of_beq_eq_true h1
  have h2' : 0 < x.d := of_decide_eq_true h2
  have h3' : 0 < y.d := of_decide_eq_true h3
  refine ⟨?_, Nat.eq_of_beq_eq_true hm⟩
  unfold PAtom.key
  have hx : (x.d : ℚ) ≠ 0 := by exact_mod_cast h2'.ne'
  have hy : (y.d : ℚ) ≠ 0 := by exact_mod_cast h3'.ne'
  rw [div_eq_div_iff hx hy]
  exact_mod_cast h1'

theorem PAtom.same_h {x y : PAtom} (h : PAtom.same x y = true) : x.h = y.h := by
  obtain ⟨hk, hm⟩ := PAtom.same_key_m h
  unfold PAtom.h
  rw [hk, hm]

def ratSum : List PAtom → ℚ
  | [] => 0
  | g :: gs => g.c * g.h + ratSum gs

theorem ratSum_cast (xs : List PAtom) :
    ((ratSum xs : ℚ) : ℝ) = wsum PAtom.c (fun p => ((p.h : ℚ) : ℝ)) xs := by
  induction xs with
  | nil => simp [ratSum, wsum]
  | cons g gs ih =>
    simp only [ratSum, wsum, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul] at ih ⊢
    rw [ih]

def psiPrep : List (ℚ × ℚ) → List PAtom
  | [] => []
  | t :: ts =>
    let r := redN t.1.num.toNat t.1.den (⌊t.1⌋).toNat
    ⟨r.1, t.1.den, r.2, t.2⟩ :: psiPrep ts

theorem psiPrep_pos (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ∀ p ∈ psiPrep xs, p.Pos := by
  induction xs with
  | nil => simp [psiPrep]
  | cons t ts ih =>
    intro p hp
    simp only [psiPrep, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨redN_pos _ _ _ ?_, t.1.den_pos⟩
      have := Rat.num_pos.mpr (h t List.mem_cons_self)
      omega
    · exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) p hp

theorem psiPrep_eval (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ClosedExpr.evalTerms (fun q : ℚ => psiR (q : ℝ)) xs =
      wsum PAtom.c (fun p => psiR ((p.key : ℚ) : ℝ)) (psiPrep xs) +
        wsum PAtom.c (fun p => ((p.h : ℚ) : ℝ)) (psiPrep xs) := by
  induction xs with
  | nil => simp [ClosedExpr.evalTerms, wsum, psiPrep]
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have ih' := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hq : (((t.1.num.toNat : ℕ) : ℚ) / (t.1.den : ℚ)) = t.1 := by
      have := Atom.ofRat_key (t := t) ht
      simpa [Atom.ofRat, Atom.key] using this
    have hr := reducePsi_redN t.1.den_pos (⌊t.1⌋).toNat t.1.num.toNat
    rw [hq] at hr
    have he := ClosedExpr.reducePsi_eval t.1 (⌊t.1⌋).toNat
    rw [hr] at he
    simp only [ClosedExpr.evalTerms, wsum, psiPrep, List.map_cons, List.sum_cons] at ih' ⊢
    have he'' : psiR (((⟨(redN t.1.num.toNat t.1.den (⌊t.1⌋).toNat).1, t.1.den,
          (redN t.1.num.toNat t.1.den (⌊t.1⌋).toNat).2, t.2⟩ : PAtom).key : ℚ) : ℝ) +
        (((⟨(redN t.1.num.toNat t.1.den (⌊t.1⌋).toNat).1, t.1.den,
          (redN t.1.num.toNat t.1.den (⌊t.1⌋).toNat).2, t.2⟩ : PAtom).h : ℚ) : ℝ) =
        psiR (t.1 : ℝ) := he
    rw [← he'']
    linear_combination ih'

theorem normPsiF_aux_pos (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ∀ p ∈ sortMerge PAtom.le PAtom.same PAtom.c PAtom.setc (psiPrep xs), p.Pos :=
  sortMerge_all (le := PAtom.le) (same := PAtom.same) (cf := PAtom.c) (setc := PAtom.setc)
    PAtom.Pos (fun _ _ hp => hp) _ (psiPrep_pos xs h)

/-- The fast `normPsi`: the rational part of the shifts, and the reduced atoms, sorted by key
with distinct keys. -/
def normPsiF (xs : List (ℚ × ℚ)) : ℚ × List (ℚ × ℚ) :=
  let A := sortMerge PAtom.le PAtom.same PAtom.c PAtom.setc (psiPrep xs)
  (ratSum A, (mergeAtoms (A.map PAtom.toAtom)).map Atom.out)

theorem normPsiF_eval (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    (((normPsiF xs).1 : ℚ) : ℝ) +
        ClosedExpr.evalTerms (fun q : ℚ => psiR (q : ℝ)) (normPsiF xs).2 =
      ClosedExpr.evalTerms (fun q : ℚ => psiR (q : ℝ)) xs := by
  rw [psiPrep_eval xs h]
  unfold normPsiF
  simp only
  rw [ratSum_cast, evalTerms_out, mergeAtoms_wsum (fun q : ℚ => psiR (q : ℝ))]
  have h1 := sortMerge_wsum (le := PAtom.le) (same := PAtom.same) (cf := PAtom.c)
    (setc := PAtom.setc) (fun p => ((p.h : ℚ) : ℝ))
    (fun e h' hs => by rw [PAtom.same_h hs]) (fun _ _ => rfl) (fun _ _ => rfl) (psiPrep xs)
  have h2 := sortMerge_wsum (le := PAtom.le) (same := PAtom.same) (cf := PAtom.c)
    (setc := PAtom.setc) (fun p => psiR ((p.key : ℚ) : ℝ))
    (fun e h' hs => by rw [(PAtom.same_key_m hs).1]) (fun _ _ => rfl) (fun _ _ => rfl)
    (psiPrep xs)
  have h3 : ∀ ys : List PAtom, wsum Atom.c (fun t => psiR ((t.key : ℚ) : ℝ)) (ys.map PAtom.toAtom) =
      wsum PAtom.c (fun p => psiR ((p.key : ℚ) : ℝ)) ys := by
    intro ys
    induction ys with
    | nil => simp [wsum]
    | cons g gs ih =>
      simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; rfl
  rw [h3, h1, h2]
  ring

theorem normPsiF_pos (xs : List (ℚ × ℚ)) (h : ∀ t ∈ xs, 0 < t.1) :
    ∀ t ∈ (normPsiF xs).2, 0 < t.1 := by
  intro t ht
  unfold normPsiF at ht
  simp only at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  have hall := mergeAtoms_all Atom.Pos (fun _ _ hp => hp)
    ((sortMerge PAtom.le PAtom.same PAtom.c PAtom.setc (psiPrep xs)).map PAtom.toAtom) (by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact normPsiF_aux_pos xs h v hv) s hs
  exact Atom.key_pos hall

#print axioms normPsiF_eval
#print axioms normPsiF_pos
#print axioms mergeQ_eval
#print axioms mergeN_eval

end CatalanCore.Uniform.Content.Generic.UR.IntEval.Norm
