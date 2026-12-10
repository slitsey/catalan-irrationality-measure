module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public meta import Lean.Elab.Tactic.Omega

/-!
# Kronecker packing for the joint G239 checks (no data)

Integer polynomials of degree at most `2100` with coefficients of size at most `2^30` are
determined by their value at the radix `radix = 2^80 + 1`.  An identity `a b + c d = e + 1429 q`
between such polynomials is therefore a single bignum identity, which the kernel evaluates on
the packed words of coefficient lists.  Reducing mod `1429` gives the identity over `ZMod 1429`.
-/

@[expose] public section

open Polynomial Finset

namespace G239Joint

/-- The packing radix (odd, not a power of two). -/
def radix : ℤ := 2 ^ 80 + 1

/-- Strict normalization at kernel arithmetic boundaries. -/
def forceInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

theorem forceInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  cases x <;> rfl

/-- Horner evaluation of a coefficient list at the radix. -/
def word : List ℤ → ℤ
  | [] => 0
  | c :: cs => forceInt (word cs) fun u => forceInt (radix * u) fun v => c + v

theorem word_correct (cs : List ℤ) : word cs = (ofCoeffList cs).eval radix := by
  induction cs with
  | nil => simp [word]
  | cons c cs ih => simp [word, forceInt_eq, ih, ofCoeffList_cons]

/-- Degree at most `2100` and coefficients of size at most `2^30`. -/
def Small (p : ℤ[X]) : Prop := p.natDegree ≤ 2100 ∧ ∀ j, |p.coeff j| ≤ 1073741824

/-- The decidable list form of `Small`. -/
def ListSmall (l : List ℤ) : Bool :=
  decide (l.length ≤ 2101) && l.all (fun a => decide (|a| ≤ (1073741824 : ℤ)))

theorem small_of_list {l : List ℤ} (h : ListSmall l = true) : Small (ofCoeffList l) := by
  simp only [ListSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, ha⟩ := h
  refine ⟨?_, fun j => ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_ofCoeffList, List.getD_eq_default]
    omega
  · rw [coeff_ofCoeffList]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact of_decide_eq_true (List.all_eq_true.mp ha _ (List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ (by omega)]
      norm_num

theorem radix_zero (P : ℤ[X]) (b : ℤ) (hb : 0 < b)
    (hc : ∀ j, |P.coeff j| < b) (he : P.eval b = 0) : P = 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    have hz : P.coeff 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ((show P.IsRoot b from he).dvd_coeff_zero) (hc 0)
    by_cases hdeg : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hz, map_zero]
    · have hd : P.divX.natDegree < n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hn]
        omega
      have he' : P.divX.eval b = 0 := by
        have hh := congrArg (fun Q : ℤ[X] => Q.eval b) (Polynomial.divX_mul_X_add P)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, hz, add_zero, he] at hh
        exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hb)
      have hi := ih P.divX.natDegree hd P.divX (fun j => by simpa using hc (j + 1)) he' rfl
      simpa only [hi, hz, zero_mul, map_zero, add_zero] using (Polynomial.divX_mul_X_add P).symm

theorem coeff_mul_bound (f g : ℤ[X]) (hf : Small f) (hg : Small g) (k : ℕ) :
    |(f * g).coeff k| ≤ (4201 : ℤ) * 1073741824 * 1073741824 := by
  by_cases hk : k ≤ 4200
  · rw [Polynomial.coeff_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hc : (↑(k + 1) : ℤ) ≤ 4201 := by exact_mod_cast (by omega : k + 1 ≤ 4201)
    calc
      ∑ v ∈ Finset.antidiagonal k, |f.coeff v.1 * g.coeff v.2| ≤
          ∑ _v ∈ Finset.antidiagonal k, (1073741824 : ℤ) * 1073741824 := by
          apply Finset.sum_le_sum
          intro v _
          rw [abs_mul]
          exact mul_le_mul (hf.2 _) (hg.2 _) (abs_nonneg _) (by norm_num)
      _ = (↑(k + 1) : ℤ) * (1073741824 * 1073741824) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (by norm_num)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_mul_le_of_le hf.1 hg.1).trans_lt (by omega)), abs_zero]
    norm_num

/-- The Kronecker identity over `ℤ`. -/
theorem kron (a b c d e q : ℤ[X]) (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d)
    (he : Small e) (hq : Small q)
    (h : a.eval radix * b.eval radix + c.eval radix * d.eval radix =
      e.eval radix + 1429 * q.eval radix) :
    a * b + c * d = e + C 1429 * q := by
  have hz : a * b + c * d - (e + C 1429 * q) = 0 := by
    apply radix_zero _ radix (by norm_num [radix])
    · intro j
      have h1 := coeff_mul_bound a b ha hb j
      have h2 := coeff_mul_bound c d hc hd j
      have h3 := he.2 j
      have h4 : |(C 1429 * q).coeff j| ≤ 1429 * 1073741824 := by
        rw [coeff_C_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hq.2 j) (by norm_num)
      simp only [coeff_sub, coeff_add]
      have e1 := abs_add_le ((a * b).coeff j) ((c * d).coeff j)
      have e2 := abs_sub ((a * b).coeff j + (c * d).coeff j)
        (e.coeff j + (C 1429 * q).coeff j)
      have e3 := abs_add_le (e.coeff j) ((C 1429 * q).coeff j)
      rw [show radix = 1208925819614629174706177 by norm_num [radix]]
      norm_num at h1 h2 h3 h4 e1 e2 e3 ⊢
      linarith
    · simp only [eval_sub, eval_add, eval_mul, eval_C]
      linarith
  linear_combination hz

/-- The Kronecker identity reduced mod `1429`. -/
theorem kronMod (a b c d e q : ℤ[X]) (ha : Small a) (hb : Small b) (hc : Small c)
    (hd : Small d) (he : Small e) (hq : Small q)
    (h : a.eval radix * b.eval radix + c.eval radix * d.eval radix =
      e.eval radix + 1429 * q.eval radix) :
    a.map (Int.castRingHom (ZMod 1429)) * b.map (Int.castRingHom (ZMod 1429)) +
      c.map (Int.castRingHom (ZMod 1429)) * d.map (Int.castRingHom (ZMod 1429)) =
    e.map (Int.castRingHom (ZMod 1429)) := by
  have := congrArg (Polynomial.map (Int.castRingHom (ZMod 1429)))
    (kron a b c d e q ha hb hc hd he hq h)
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
    Int.coe_castRingHom, show ((1429 : ℤ) : ZMod 1429) = 0 by decide,
    Polynomial.C_0, zero_mul, add_zero] using this

/-- List form of `kronMod`: the hypothesis is a single bignum identity on packed words. -/
theorem kronModList (A B C' D E Q : List ℤ)
    (hs : (ListSmall A && ListSmall B && ListSmall C' && ListSmall D && ListSmall E &&
      ListSmall Q) = true)
    (h : word A * word B + word C' * word D = word E + 1429 * word Q) :
    (ofCoeffList A).map (Int.castRingHom (ZMod 1429)) *
        (ofCoeffList B).map (Int.castRingHom (ZMod 1429)) +
      (ofCoeffList C').map (Int.castRingHom (ZMod 1429)) *
        (ofCoeffList D).map (Int.castRingHom (ZMod 1429)) =
    (ofCoeffList E).map (Int.castRingHom (ZMod 1429)) := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  exact kronMod _ _ _ _ _ _ (small_of_list h1) (small_of_list h2) (small_of_list h3)
    (small_of_list h4) (small_of_list h5) (small_of_list h6)
    (by simpa only [word_correct] using h)

/-- Derivative of a coefficient list: the tail with the index multipliers. -/
def derivTail : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: as => ((k : ℤ) * a) :: derivTail (k + 1) as

theorem derivTail_getD (k j : ℕ) (xs : List ℤ) :
    (derivTail k xs).getD j 0 = ((k + j : ℕ) : ℤ) * xs.getD j 0 := by
  induction xs generalizing j k with
  | nil => simp [derivTail]
  | cons a as ih =>
    cases j with
    | zero => simp [derivTail]
    | succ j =>
      simp only [derivTail, List.getD_cons_succ, ih]
      congr 2
      omega

theorem derivative_ofCoeffList (xs : List ℤ) :
    (ofCoeffList xs).derivative = ofCoeffList (derivTail 1 xs.tail) := by
  ext j
  rw [coeff_derivative, coeff_ofCoeffList, coeff_ofCoeffList, derivTail_getD]
  cases xs with
  | nil => simp
  | cons a as =>
    rw [List.tail_cons, List.getD_cons_succ, Nat.cast_add, Nat.cast_one]
    push_cast
    ring

/-- `X^1429 - X` as a coefficient list. -/
def rootList : List ℤ := [0, -1] ++ List.replicate 1427 0 ++ [1]

theorem rootList_poly : ofCoeffList rootList = (X : ℤ[X]) ^ 1429 - X := by
  have h (n : ℕ) : ofCoeffList (List.replicate n (0 : ℤ) ++ [1]) = X ^ n := by
    induction n with
    | zero => simp [ofCoeffList_cons]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, ofCoeffList_zero_cons, ih, pow_succ']
  unfold rootList
  change ofCoeffList (0 :: (-1) :: (List.replicate 1427 0 ++ [1])) = _
  rw [ofCoeffList_zero_cons, ofCoeffList_cons, h]
  rw [C_neg, C_1]
  ring

end G239Joint
