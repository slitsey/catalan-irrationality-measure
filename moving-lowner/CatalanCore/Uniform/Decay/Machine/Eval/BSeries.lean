module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv

@[expose] public section

/-!# DF05 pw-assemble: truncated formal power series on balls (the chart Taylor model, algebra)

`BSeries` is a list of balls `A_0 .. A_{K-1}`. It encloses a coefficient sequence `a : ℕ → ℂ` when
`a j ∈ A_j` for `j < K`. The operations are the coefficientwise operations on sequences, so their
soundness is pure algebra (no analysis): the link with analytic functions (`a_j` the Taylor coefficients)
and the Cauchy remainder are in `Eval/Chart`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Finset

structure BSeries where
  coeffs : List FBall

namespace BSeries

def len (A : BSeries) : ℕ := A.coeffs.length

def get (A : BSeries) (j : ℕ) : FBall := A.coeffs.getD j FBall.zero

/-- `a` is enclosed. -/
def Contains (S : ℕ) (A : BSeries) (a : ℕ → ℂ) : Prop :=
  ∀ j, j < A.len → (A.get j).Contains S (a j)

/-- Sum of a list of balls. -/
def bsum (l : List FBall) : FBall := l.foldl FBall.add FBall.zero

theorem bsum_sound {S : ℕ} {ι : Type} (l : List ι) (bs : ι → FBall) (vs : ι → ℂ)
    (h : ∀ i ∈ l, (bs i).Contains S (vs i)) : (bsum (l.map bs)).Contains S ((l.map vs).sum) := by
  have key : ∀ (l : List ι), (∀ i ∈ l, (bs i).Contains S (vs i)) → ∀ (acc : FBall) (v : ℂ),
      acc.Contains S v → ((l.map bs).foldl FBall.add acc).Contains S (v + (l.map vs).sum) := by
    intro l
    induction l with
    | nil => intro _ acc v hv; simpa using hv
    | cons i l ih =>
      intro hl acc v hv
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      have := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (FBall.add acc (bs i)) (v + vs i)
        (FBall.add_sound hv (hl i List.mem_cons_self))
      rw [show v + (vs i + (l.map vs).sum) = v + vs i + (l.map vs).sum by ring]
      exact this
  have := key l h FBall.zero 0 (FBall.zero_sound S)
  simpa [bsum] using this

def const (c : FBall) : BSeries := ⟨[c]⟩

/-- Coefficientwise sum, truncated to the shorter length. -/
def add (A B : BSeries) : BSeries :=
  ⟨(List.range (min A.len B.len)).map fun j => FBall.add (A.get j) (B.get j)⟩

def neg (A : BSeries) : BSeries := ⟨A.coeffs.map FBall.neg⟩

def sub (A B : BSeries) : BSeries := add A (neg B)

def scale (S : ℕ) (c : FBall) (A : BSeries) : BSeries := ⟨A.coeffs.map (FBall.mul S c)⟩

/-- Cauchy product, truncated to the shorter length: coefficient `k` uses only the coefficients `≤ k`. -/
def mul (S : ℕ) (A B : BSeries) : BSeries :=
  ⟨(List.range (min A.len B.len)).map fun k =>
    bsum ((List.range (k + 1)).map fun i => FBall.mul S (A.get i) (B.get (k - i)))⟩

/-- The Cauchy product of coefficient sequences. -/
def seqMul (a b : ℕ → ℂ) (k : ℕ) : ℂ := ∑ i ∈ range (k + 1), a i * b (k - i)

theorem len_add (A B : BSeries) : (add A B).len = min A.len B.len := by simp [add, len]
theorem len_mul (S : ℕ) (A B : BSeries) : (mul S A B).len = min A.len B.len := by simp [mul, len]
theorem len_scale (S : ℕ) (c : FBall) (A : BSeries) : (scale S c A).len = A.len := by simp [scale, len]

theorem const_sound {S : ℕ} {c : FBall} {v : ℂ} (h : c.Contains S v) :
    (const c).Contains S (fun j => if j = 0 then v else 0) := by
  intro j hj
  simp only [const, len, List.length_singleton] at hj
  have : j = 0 := by omega
  subst this
  simpa [get, const] using h

theorem get_eq (A : BSeries) {j : ℕ} (hj : j < A.len) : A.get j = A.coeffs[j] := by
  simp only [get, len] at *
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem list_sum_range (f : ℕ → ℂ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem add_sound {S : ℕ} (hS : 0 < S) {A B : BSeries} {a b : ℕ → ℂ} (ha : A.Contains S a)
    (hb : B.Contains S b) : (add A B).Contains S (fun j => a j + b j) := by
  intro j hj
  rw [len_add] at hj
  have h1 : j < A.len := lt_of_lt_of_le hj (min_le_left _ _)
  have h2 : j < B.len := lt_of_lt_of_le hj (min_le_right _ _)
  have hj' : j < (add A B).len := by rw [len_add]; exact hj
  rw [get_eq _ hj']
  have : (add A B).coeffs[j] = FBall.add (A.get j) (B.get j) := by
    simp [add]
  rw [this]
  exact FBall.add_sound (ha j h1) (hb j h2)

theorem neg_sound {S : ℕ} {A : BSeries} {a : ℕ → ℂ} (ha : A.Contains S a) :
    (neg A).Contains S (fun j => -a j) := by
  intro j hj
  have hj' : j < A.len := by simpa [neg, len] using hj
  rw [get_eq _ hj]
  have : (neg A).coeffs[j] = FBall.neg (A.get j) := by
    rw [get_eq _ hj']; simp [neg]; rfl
  rw [this]
  exact FBall.neg_sound (ha j hj')

theorem scale_sound {S : ℕ} (hS : 0 < S) {c : FBall} {v : ℂ} {A : BSeries} {a : ℕ → ℂ}
    (hc : c.Contains S v) (ha : A.Contains S a) : (scale S c A).Contains S (fun j => v * a j) := by
  intro j hj
  have hj' : j < A.len := by simpa [scale, len] using hj
  rw [get_eq _ hj]
  have : (scale S c A).coeffs[j] = FBall.mul S c (A.get j) := by
    rw [get_eq _ hj']; simp [scale]; rfl
  rw [this]
  exact FBall.mul_sound hS hc (ha j hj')

theorem mul_sound {S : ℕ} (hS : 0 < S) {A B : BSeries} {a b : ℕ → ℂ} (ha : A.Contains S a)
    (hb : B.Contains S b) : (mul S A B).Contains S (seqMul a b) := by
  intro k hk
  rw [len_mul] at hk
  have hkA : k < A.len := lt_of_lt_of_le hk (min_le_left _ _)
  have hkB : k < B.len := lt_of_lt_of_le hk (min_le_right _ _)
  have hk' : k < (mul S A B).len := by rw [len_mul]; exact hk
  rw [get_eq _ hk']
  have : (mul S A B).coeffs[k] = bsum ((List.range (k + 1)).map fun i =>
      FBall.mul S (A.get i) (B.get (k - i))) := by
    simp [mul]
  rw [this]
  have hs := bsum_sound (S := S) (List.range (k + 1))
    (fun i => FBall.mul S (A.get i) (B.get (k - i))) (fun i => a i * b (k - i))
    (fun i hi => FBall.mul_sound hS (ha i (by have := List.mem_range.mp hi; omega)) (hb (k - i) (by omega)))
  rw [list_sum_range] at hs
  exact hs

/-! ### Powers and inverse -/

def one (S : ℕ) : BSeries := const (FBall.one S)

def pow (S : ℕ) (A : BSeries) : ℕ → BSeries
  | 0 => ⟨(List.replicate A.len FBall.zero).mapIdx fun j _ => if j = 0 then FBall.one S else FBall.zero⟩
  | n + 1 => mul S (pow S A n) A

/-- The sequence `a^n` (Cauchy powers). -/
def seqPow (a : ℕ → ℂ) : ℕ → (ℕ → ℂ)
  | 0 => fun j => if j = 0 then 1 else 0
  | n + 1 => seqMul (seqPow a n) a

theorem len_pow (S : ℕ) (A : BSeries) (n : ℕ) : (pow S A n).len = A.len := by
  induction n with
  | zero => simp [pow, len]
  | succ n ih => simp [pow, len_mul, ih]

theorem pow_sound {S : ℕ} (hS : 0 < S) {A : BSeries} {a : ℕ → ℂ} (ha : A.Contains S a) (n : ℕ) :
    (pow S A n).Contains S (seqPow a n) := by
  induction n with
  | zero =>
    intro j hj
    have hj' : j < A.len := by simpa [pow, len] using hj
    rw [get_eq _ hj]
    by_cases h0 : j = 0
    · subst h0
      have : (pow S A 0).coeffs[0] = FBall.one S := by simp [pow]
      rw [this]; simpa [seqPow] using FBall.one_sound hS
    · have : (pow S A 0).coeffs[j] = FBall.zero := by simp [pow, h0]
      rw [this]; simpa [seqPow, h0] using FBall.zero_sound S
  | succ n ih => exact mul_sound hS ih ha

/-- The first `n` coefficients of `1/A`, from the ball `i0` of `1/a_0`:
`b_0 = 1/a_0`, `b_k = -b_0 Σ_{i=1}^{k} a_i b_{k-i}`. -/
def invAux (S : ℕ) (A : BSeries) (i0 : FBall) : ℕ → List FBall
  | 0 => []
  | k + 1 =>
    let prev := invAux S A i0 k
    prev ++ [if k = 0 then i0 else
      FBall.neg (FBall.mul S i0 (bsum ((List.range k).map fun i =>
        FBall.mul S (A.get (i + 1)) (prev.getD (k - 1 - i) FBall.zero))))]

theorem length_invAux (S : ℕ) (A : BSeries) (i0 : FBall) (n : ℕ) : (invAux S A i0 n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [invAux, ih]

/-- `1/A`, `none` unless the constant term is certified nonzero. -/
def inv? (S : ℕ) (A : BSeries) : Option BSeries :=
  match A.coeffs.head? with
  | none => none
  | some a0 => (FBall.inv? S a0).map fun i0 => ⟨invAux S A i0 A.len⟩

theorem invAux_sound {S : ℕ} (hS : 0 < S) {A : BSeries} {a b : ℕ → ℂ} (ha : A.Contains S a)
    (hinv : ∀ k, seqMul a b k = if k = 0 then 1 else 0) {i0 : FBall} (ha0 : a 0 ≠ 0)
    (hi0 : i0.Contains S (a 0)⁻¹) :
    ∀ n, n ≤ A.len → ∀ k, k < n → ((invAux S A i0 n).getD k FBall.zero).Contains S (b k) := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    by_cases hkn : k < n
    · have : (invAux S A i0 (n + 1)).getD k FBall.zero = (invAux S A i0 n).getD k FBall.zero := by
        simp only [invAux]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [length_invAux]; exact hkn)]
      rw [this]; exact ih' k hkn
    · have hk' : k = n := by omega
      subst hk'
      have hlen : (invAux S A i0 k).length = k := length_invAux S A i0 k
      have hget : (invAux S A i0 (k + 1)).getD k FBall.zero =
          (if k = 0 then i0 else
            FBall.neg (FBall.mul S i0 (bsum ((List.range k).map fun i =>
              FBall.mul S (A.get (i + 1)) ((invAux S A i0 k).getD (k - 1 - i) FBall.zero))))) := by
        simp only [invAux]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [length_invAux])]
        simp [hlen]
      rw [hget]
      by_cases h0 : k = 0
      · subst h0
        simp only [if_true]
        have hb0 : b 0 = (a 0)⁻¹ := by
          have := hinv 0
          simp [seqMul] at this
          field_simp
          linear_combination this
        rw [hb0]; exact hi0
      · simp only [h0, if_false]
        have hsum := bsum_sound (S := S) (List.range k)
          (fun i => FBall.mul S (A.get (i + 1)) ((invAux S A i0 k).getD (k - 1 - i) FBall.zero))
          (fun i => a (i + 1) * b (k - 1 - i))
          (fun i hi => by
            have hi' := List.mem_range.mp hi
            exact FBall.mul_sound hS (ha (i + 1) (by omega)) (ih' (k - 1 - i) (by omega)))
        rw [list_sum_range] at hsum
        have hm := FBall.neg_sound (FBall.mul_sound hS hi0 hsum)
        have hval : b k = -((a 0)⁻¹ * ∑ i ∈ range k, a (i + 1) * b (k - 1 - i)) := by
          have h1 := hinv k
          simp only [seqMul, h0, if_false] at h1
          rw [Finset.sum_range_succ'] at h1
          have e : ∑ i ∈ range k, a (i + 1) * b (k - (i + 1)) = ∑ i ∈ range k, a (i + 1) * b (k - 1 - i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 2; omega
          rw [e] at h1
          simp only [Nat.sub_zero] at h1
          field_simp
          linear_combination h1
        rw [hval]; exact hm

theorem inv?_sound {S : ℕ} (hS : 0 < S) {A I : BSeries} {a b : ℕ → ℂ} (ha : A.Contains S a)
    (hinv : ∀ k, seqMul a b k = if k = 0 then 1 else 0) (h : inv? S A = some I) :
    a 0 ≠ 0 ∧ I.Contains S b := by
  unfold inv? at h
  cases hh : A.coeffs.head? with
  | none => rw [hh] at h; simp at h
  | some a0 =>
    rw [hh] at h
    dsimp only at h
    cases hi : FBall.inv? S a0 with
    | none => rw [hi] at h; simp at h
    | some i0 =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hlen : 0 < A.len := by
        cases hc : A.coeffs with
        | nil => rw [hc] at hh; simp at hh
        | cons x t => simp [len, hc]
      have hg : A.get 0 = a0 := by
        cases hc : A.coeffs with
        | nil => rw [hc] at hh; simp at hh
        | cons x t => rw [hc] at hh; simp at hh; simp [get, hc, hh]
      have h0 := ha 0 hlen
      rw [hg] at h0
      obtain ⟨ha0, hi0⟩ := FBall.inv?_sound hS h0 hi
      refine ⟨ha0, fun j hj => ?_⟩
      have hjA : j < A.len := by
        have h1 := length_invAux S A i0 A.len
        have h2 : j < (invAux S A i0 A.len).length := hj
        omega
      have key := invAux_sound hS ha hinv ha0 hi0 A.len le_rfl j hjA
      simpa [get] using key

end BSeries

end CatalanCore.Uniform.Decay.Machine.Eval
