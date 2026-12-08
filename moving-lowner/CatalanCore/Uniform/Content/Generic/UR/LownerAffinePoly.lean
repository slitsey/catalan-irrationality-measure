module

public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial -- kernel-ok: namespace for denotation lemmas only

/-- Integer coefficients in increasing degree. Operations discard only
trailing zero coefficients. -/
abbrev LownerAffinePoly := List ℤ

namespace LownerAffinePoly

noncomputable def denote : LownerAffinePoly → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * denote cs

def trim : LownerAffinePoly → LownerAffinePoly
  | [] => []
  | c :: cs =>
    match trim cs with
    | [] => if c == 0 then [] else [c]
    | d :: ds => c :: d :: ds

@[simp] theorem denote_trim (a : LownerAffinePoly) : denote (trim a) = denote a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    cases h : trim as with
    | nil =>
      rw [h] at ih
      simp only [trim, h]
      change denote (if a == 0 then [] else [a]) = C a + X * denote as
      rw [← ih]
      by_cases ha : a = 0 <;> simp [ha, denote]
    | cons d ds =>
      rw [h] at ih
      simp only [trim, h]
      change C a + X * denote (d :: ds) = C a + X * denote as
      rw [ih]

private def addRaw : LownerAffinePoly → LownerAffinePoly → LownerAffinePoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addRaw xs ys

private theorem denote_addRaw (a b : LownerAffinePoly) :
    denote (addRaw a b) = denote a + denote b := by
  induction a generalizing b with
  | nil => simp [addRaw, denote]
  | cons a as ih =>
    cases b with
    | nil => simp [addRaw, denote]
    | cons b bs =>
      simp only [addRaw, denote, ih, map_add]
      ring

private theorem denote_map_mul (c : ℤ) (a : LownerAffinePoly) :
    denote (a.map (c * ·)) = C c * denote a := by
  induction a with
  | nil => simp [denote]
  | cons a as ih =>
    simp only [List.map_cons, denote, ih, map_mul]
    ring

private def mulRaw : LownerAffinePoly → LownerAffinePoly → LownerAffinePoly
  | [], _ => []
  | c :: cs, a =>
    if c == 0 then 0 :: mulRaw cs a
    else addRaw (a.map (c * ·)) (0 :: mulRaw cs a)

private theorem denote_mulRaw (a b : LownerAffinePoly) :
    denote (mulRaw a b) = denote a * denote b := by
  induction a with
  | nil => simp [mulRaw, denote]
  | cons a as ih =>
    by_cases ha : a = 0
    · subst a
      simp [mulRaw, denote, ih, mul_assoc]
    · simp [mulRaw, ha, denote_addRaw, denote_map_mul, denote, ih]
      ring

def sub (a b : LownerAffinePoly) : LownerAffinePoly :=
  trim (addRaw a (b.map fun c => -c))

def mul (a b : LownerAffinePoly) : LownerAffinePoly :=
  trim (mulRaw a b)

@[simp] theorem denote_sub (a b : LownerAffinePoly) :
    denote (sub a b) = denote a - denote b := by
  unfold sub
  rw [denote_trim, denote_addRaw, sub_eq_add_neg]
  have h : (fun c : ℤ => -c) = fun c => (-1 : ℤ) * c := by funext c; ring
  rw [h, denote_map_mul]
  simp

@[simp] theorem denote_mul (a b : LownerAffinePoly) :
    denote (mul a b) = denote a * denote b := by simp [mul, denote_mulRaw]

private theorem coeff_denote (a : LownerAffinePoly) (i : ℕ) :
    (denote a).coeff i = (a[i]?).getD 0 := by
  induction a generalizing i with
  | nil => simp [denote]
  | cons a as ih =>
    cases i with
    | zero => simp [denote]
    | succ i =>
      simp only [denote]
      rw [mul_comm X (denote as)]
      simp [Polynomial.coeff_mul_X, ih]
      exact Polynomial.coeff_C_succ

theorem denote_zero_iff (a : LownerAffinePoly) : denote a = 0 ↔ trim a = [] := by
  induction a with
  | nil => simp [denote, trim]
  | cons a as ih =>
    have hc : denote (a :: as) = 0 ↔ a = 0 ∧ denote as = 0 := by
      constructor
      · intro h
        have ha := congrArg (fun P : Polynomial ℤ => P.coeff 0) h
        have hz (k : ℕ) := congrArg (fun P : Polynomial ℤ => P.coeff (k + 1)) h
        refine ⟨by simpa [coeff_denote] using ha, ?_⟩
        ext k
        simpa [coeff_denote] using hz k
      · rintro ⟨rfl, h⟩
        simp [denote, h]
    rw [hc, ih]
    cases h : trim as <;> simp [trim, h]

private noncomputable def highDenote (a : LownerAffinePoly) : Polynomial ℤ :=
  denote a.reverse

private theorem denote_append (a b : LownerAffinePoly) :
    denote (a ++ b) = denote a + X ^ a.length * denote b := by
  induction a with
  | nil => simp [denote]
  | cons a as ih =>
    simp only [List.cons_append, denote, ih, List.length_cons, pow_succ]
    ring

private theorem highDenote_cons (a : ℤ) (as : LownerAffinePoly) :
    highDenote (a :: as) = C a * X ^ as.length + highDenote as := by
  simp only [highDenote, List.reverse_cons, denote_append, List.length_reverse, denote,
    mul_zero, add_zero]
  ring

/-- Subtract a multiple of the divisor tail aligned at the leading end.
The quotient step has already discharged the omitted leading coefficient. -/
private def subtractTail (a : ℤ) : LownerAffinePoly → LownerAffinePoly → LownerAffinePoly
  | rs, [] => rs
  | [], _ :: _ => []
  | r :: rs, q :: qs => (r - a * q) :: subtractTail a rs qs

private theorem length_subtractTail (a : ℤ) (rs qs : LownerAffinePoly) :
    (subtractTail a rs qs).length = rs.length := by
  induction rs generalizing qs with
  | nil => cases qs <;> rfl
  | cons r rs ih => cases qs <;> simp [subtractTail, ih]

private theorem highDenote_subtractTail (a : ℤ) (rs qs : LownerAffinePoly)
    (h : qs.length ≤ rs.length) :
    highDenote (subtractTail a rs qs) =
      highDenote rs - C a * X ^ (rs.length - qs.length) * highDenote qs := by
  induction rs generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [subtractTail, highDenote, denote]
    | cons q qs => simp at h
  | cons r rs ih =>
    cases qs with
    | nil => simp [subtractTail, highDenote, denote]
    | cons q qs =>
      have h' : qs.length ≤ rs.length := by simpa using h
      have hdeg : rs.length - qs.length + qs.length = rs.length := Nat.sub_add_cancel h'
      simp only [subtractTail, highDenote_cons, length_subtractTail, ih qs h',
        List.length_cons, Nat.succ_sub_succ_eq_sub, map_sub, map_mul]
      have hp : (X : Polynomial ℤ) ^ (rs.length - qs.length) * X ^ qs.length =
          X ^ rs.length := by rw [← pow_add, hdeg]
      calc
        _ = C r * X ^ rs.length + highDenote rs -
            C a * C q * (X ^ (rs.length - qs.length) * X ^ qs.length) -
            C a * X ^ (rs.length - qs.length) * highDenote qs := by rw [hp]; ring
        _ = _ := by ring

private def divideLeading (q : ℤ) (qs : LownerAffinePoly) :
    ℕ → LownerAffinePoly → Option LownerAffinePoly
  | 0, rs => if rs.all (· == 0) then some [] else none
  | n + 1, rs =>
    if rs.length ≤ qs.length then
      if rs.all (· == 0) then some [] else none
    else
      match rs with
      | [] => none
      | r :: rs =>
        let a := r / q
        if a * q == r then
          (divideLeading q qs n (subtractTail a rs qs)).map (a :: ·)
        else none

/-- Checked exact division, with structurally bounded quotient recursion. -/
def exactDiv (a b : LownerAffinePoly) : Option LownerAffinePoly :=
  match (trim b).reverse with
  | [] => none
  | q :: qs =>
    let ra := (trim a).reverse
    (divideLeading q qs ra.length ra).map fun out => trim out.reverse

private theorem highDenote_all_zero (rs : LownerAffinePoly) (h : rs.all (· == 0) = true) :
    highDenote rs = 0 := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [highDenote_cons, h.1, ih h.2]

private theorem divideLeading_spec (q : ℤ) (qs : LownerAffinePoly)
    (n : ℕ) (rs out : LownerAffinePoly) (hf : rs.length ≤ n)
    (h : divideLeading q qs n rs = some out) :
    out.length = rs.length - qs.length ∧
      highDenote rs = highDenote (q :: qs) * highDenote out := by
  induction n generalizing rs out with
  | zero =>
    have hrs : rs = [] := List.length_eq_zero_iff.mp (by omega)
    subst rs
    simp [divideLeading] at h
    subst out
    simp [highDenote, denote]
  | succ n ih =>
    by_cases hl : rs.length ≤ qs.length
    · simp only [divideLeading, ite_eq_left hl] at h
      split at h
      · rename_i hz
        cases h
        rw [highDenote_all_zero rs hz]
        simp [Nat.sub_eq_zero_of_le hl, highDenote, denote]
      · contradiction
    · cases rs with
      | nil => simp at hl
      | cons r rs =>
        have hlen : qs.length ≤ rs.length := by simp at hl; omega
        have hfuel : (subtractTail (r / q) rs qs).length ≤ n := by
          rw [length_subtractTail]
          simpa using hf
        simp only [divideLeading, ite_eq_right hl] at h
        split at h
        · rename_i ha
          have ha' : (r / q) * q = r := beq_iff_eq.mp ha
          cases hx : divideLeading q qs n (subtractTail (r / q) rs qs) with
          | none => simp [hx] at h
          | some xs =>
            simp only [hx, Option.map_some, Option.some.injEq] at h
            subst out
            obtain ⟨hxs, hmain⟩ := ih _ _ hfuel hx
            rw [length_subtractTail] at hxs
            refine ⟨by simp [hxs]; omega, ?_⟩
            rw [highDenote_subtractTail (r / q) rs qs hlen] at hmain
            have hp : X ^ rs.length = X ^ qs.length * (X : Polynomial ℤ) ^ xs.length := by
              rw [← pow_add, hxs]
              congr 1
              omega
            have hc : C r = C (r / q) * C q := by rw [← map_mul, ha']
            rw [highDenote_cons r, highDenote_cons (r / q), hp, hc]
            rw [show (X : Polynomial ℤ) ^ (rs.length - qs.length) = X ^ xs.length by rw [hxs]] at hmain
            have hd := sub_eq_iff_eq_add.mp hmain
            rw [hd, highDenote_cons q]
            ring
        · contradiction

theorem exactDiv_spec {a b out : LownerAffinePoly} (h : exactDiv a b = some out) :
    denote a = denote b * denote out := by
  unfold exactDiv at h
  split at h
  · contradiction
  · rename_i q qs hq
    let ra := (trim a).reverse
    cases hr : divideLeading q qs ra.length ra with
    | none =>
      change (divideLeading q qs ra.length ra).map _ = some out at h
      simp [hr] at h
    | some xs =>
      change (divideLeading q qs ra.length ra).map _ = some out at h
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst out
      have hm := (divideLeading_spec q qs ra.length ra xs le_rfl hr).2
      change (trim b).reverse = q :: qs at hq
      rw [← hq] at hm
      simpa [highDenote, ra] using hm

theorem trim_idempotent (a : LownerAffinePoly) : trim (trim a) = trim a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    cases h : trim as with
    | nil =>
      simp only [trim, h]
      by_cases ha : a = 0 <;> simp [trim, ha]
    | cons x xs =>
      rw [h] at ih
      simp only [trim, h]
      change trim (a :: x :: xs) = a :: x :: xs
      unfold trim
      rw [ih]

theorem exactDiv_trim {a b out : LownerAffinePoly} (h : exactDiv a b = some out) :
    trim out = out := by
  unfold exactDiv at h
  split at h
  · contradiction
  · obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact trim_idempotent z.reverse

/-- Canonical lists compare to zero by their empty constructor. -/
def Normal := {a : LownerAffinePoly // trim a = a}

namespace Normal

instance : Zero Normal := ⟨⟨[], rfl⟩⟩
instance : DecidableEq Normal := inferInstanceAs (DecidableEq {a : LownerAffinePoly // trim a = a})
instance : Inhabited Normal := ⟨0⟩

def ofList (a : LownerAffinePoly) : Normal :=
  ⟨trim a, trim_idempotent a⟩

noncomputable def poly (a : Normal) : Polynomial ℤ := denote a.1

@[simp] theorem poly_ofList (a : LownerAffinePoly) : (ofList a).poly = denote a :=
  denote_trim a

@[simp] theorem poly_zero : (0 : Normal).poly = 0 := rfl

theorem poly_eq_zero_iff (a : Normal) : a.poly = 0 ↔ a = 0 := by
  rw [poly, denote_zero_iff, a.property]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def sub (a b : Normal) : Normal :=
  ⟨LownerAffinePoly.sub a.1 b.1, trim_idempotent _⟩

def mul (a b : Normal) : Normal :=
  ⟨LownerAffinePoly.mul a.1 b.1, trim_idempotent _⟩

def exactDiv (a b : Normal) : Option Normal :=
  match h : LownerAffinePoly.exactDiv a.1 b.1 with
  | none => none
  | some q => some ⟨q, exactDiv_trim h⟩

@[simp] theorem poly_sub (a b : Normal) : (a.sub b).poly = a.poly - b.poly :=
  denote_sub a.1 b.1

@[simp] theorem poly_mul (a b : Normal) : (a.mul b).poly = a.poly * b.poly :=
  denote_mul a.1 b.1

theorem exactDiv_poly {a b out : Normal} (h : a.exactDiv b = some out) :
    a.poly = b.poly * out.poly := by
  unfold exactDiv at h
  split at h
  · contradiction
  · rename_i q hq
    cases h
    exact exactDiv_spec hq

end Normal

/-- A single coefficient of the product. Comparing the highest coefficient
first avoids constructing either full cross product. -/
private def productCoeff : LownerAffinePoly → LownerAffinePoly → ℕ → ℤ
  | [], _, _ => 0
  | a :: as, b, 0 => a * b.headD 0
  | a :: as, b, n + 1 =>
    let rest := productCoeff as b n
    let c := (b[n + 1]?).getD 0
    if a == 0 || c == 0 then rest else a * c + rest

private theorem productCoeff_eq (a b : LownerAffinePoly) (n : ℕ) :
    productCoeff a b n = (denote a * denote b).coeff n := by
  induction a generalizing n with
  | nil => simp [productCoeff, denote]
  | cons a as ih =>
    have h : denote (a :: as) * denote b =
        C a * denote b + (denote as * denote b) * X := by
      simp only [denote]
      ring
    rw [h, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases n with
    | zero =>
      simp only [productCoeff, Polynomial.coeff_mul_X_zero, add_zero, coeff_denote]
      cases b <;> rfl
    | succ n =>
      rw [Polynomial.coeff_mul_X, ← ih n, coeff_denote]
      by_cases ha : a = 0 <;> by_cases hb : (b[n + 1]?).getD 0 = 0 <;>
        simp [productCoeff, ha, hb]

private theorem productCoeff_zero (a b : LownerAffinePoly) (n : ℕ)
    (h : a.length + b.length ≤ n + 1) :
    productCoeff a b n = 0 := by
  induction a generalizing n with
  | nil => rfl
  | cons a as ih =>
    cases n with
    | zero =>
      have hb : b = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      simp [productCoeff, hb]
    | succ n =>
      have hb : b.length ≤ n + 1 := by simp only [List.length_cons] at h; omega
      have hrec : as.length + b.length ≤ n + 1 := by simp only [List.length_cons] at h; omega
      simp only [productCoeff, List.getElem?_eq_none hb, Option.getD_none, beq_self_eq_true,
        Bool.or_true, ite_true]
      exact ih n hrec

private def compareProductsAt (a b c d : LownerAffinePoly) : ℕ → Bool
  | 0 => productCoeff a b 0 == productCoeff c d 0
  | n + 1 =>
    (productCoeff a b (n + 1) == productCoeff c d (n + 1)) && compareProductsAt a b c d n

private theorem compareProductsAt_iff (a b c d : LownerAffinePoly) (n : ℕ) :
    compareProductsAt a b c d n = true ↔ ∀ j ≤ n, productCoeff a b j = productCoeff c d j := by
  induction n with
  | zero => simp [compareProductsAt]
  | succ n ih =>
    simp only [compareProductsAt, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h, hr⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with he | hl
      · exact he ▸ h
      · exact hr j (by omega)
    · intro h
      exact ⟨h _ le_rfl, fun j hj => h j (by omega)⟩

def productsEqual (a b c d : LownerAffinePoly) : Bool :=
  compareProductsAt a b c d (max (a.length + b.length) (c.length + d.length) - 2)

theorem productsEqual_iff (a b c d : LownerAffinePoly) :
    productsEqual a b c d = true ↔ denote a * denote b = denote c * denote d := by
  rw [productsEqual, compareProductsAt_iff]
  constructor
  · intro h
    ext j
    rw [← productCoeff_eq, ← productCoeff_eq]
    by_cases hj : j ≤ max (a.length + b.length) (c.length + d.length) - 2
    · exact h _ hj
    · have hmax : max (a.length + b.length) (c.length + d.length) ≤ j + 1 := by omega
      have h1 : a.length + b.length ≤ j + 1 := (le_max_left _ _).trans hmax
      have h2 : c.length + d.length ≤ j + 1 := (le_max_right _ _).trans hmax
      rw [productCoeff_zero a b j h1, productCoeff_zero c d j h2]
  · intro h j _
    rw [productCoeff_eq, productCoeff_eq, h]

#print axioms productsEqual_iff
#print axioms denote_zero_iff
#print axioms exactDiv_spec

end LownerAffinePoly

end CatalanCore.Uniform.Content.Generic.UR
