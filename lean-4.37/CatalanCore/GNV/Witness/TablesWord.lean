module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.GetD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public meta import Lean.Elab.Tactic.Omega

/-!
# Packed digit words (shared stage A calculus)

A row of residues is one natural number `w = ∑ i, d_i R^i` (radix `R`, odd, not a power of two:
the kernel hashes Nat literals by their low 64 bits).  `dig R w i` is its `i`-th digit.  Linear
operations on rows (add, scalar multiple, shift, truncation + reduction, linear combination) are
a few bignum operations; their digitwise meaning is proved here once, with the carry bounds
stated as hypotheses.  No data appears in this file.
-/

@[expose] public section

open scoped BigOperators

namespace CatalanCore.GNV.Witness

/-- Strict normalization at kernel arithmetic boundaries. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- The `i`-th digit of `w` in radix `R`. -/
def dig (R w i : ℕ) : ℕ := w / R ^ i % R

/-- All digits are at most `B`. -/
def Bnd (R B w : ℕ) : Prop := ∀ i, dig R w i ≤ B

theorem dig_zero (R w : ℕ) : dig R w 0 = w % R := by simp [dig]

theorem dig_succ (R w i : ℕ) : dig R w (i + 1) = dig R (w / R) i := by
  unfold dig
  rw [pow_succ, mul_comm (R ^ i) R, ← Nat.div_div_eq_div_mul]

theorem dig_lt {R : ℕ} (hR : 0 < R) (w i : ℕ) : dig R w i < R := Nat.mod_lt _ hR

theorem dig_div_pow (R w s i : ℕ) : dig R (w / R ^ s) i = dig R w (i + s) := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm s i]

theorem Bnd.div {R B w : ℕ} (h : Bnd R B w) : Bnd R B (w / R) := fun i => by
  rw [← dig_succ]; exact h _

theorem Bnd.mono {R B B' w : ℕ} (h : Bnd R B w) (hB : B ≤ B') : Bnd R B' w :=
  fun i => (h i).trans hB

theorem dig_add {R A B a b : ℕ} (hR : 0 < R) (ha : Bnd R A a) (hb : Bnd R B b)
    (hAB : A + B < R) (i : ℕ) : dig R (a + b) i = dig R a i + dig R b i := by
  induction i generalizing a b with
  | zero =>
    have h1 := ha 0
    have h2 := hb 0
    simp only [dig_zero] at *
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    have h1 := ha 0
    have h2 := hb 0
    simp only [dig_zero] at h1 h2
    rw [dig_succ, dig_succ, dig_succ, Nat.add_div hR, if_neg (by omega), add_zero]
    exact ih ha.div hb.div

theorem Bnd.add {R A B a b : ℕ} (hR : 0 < R) (ha : Bnd R A a) (hb : Bnd R B b)
    (hAB : A + B < R) : Bnd R (A + B) (a + b) := fun i => by
  rw [dig_add hR ha hb hAB]
  exact Nat.add_le_add (ha i) (hb i)

theorem dig_mul {R A c a : ℕ} (hR : 0 < R) (ha : Bnd R A a) (hc : c * A < R) (i : ℕ) :
    dig R (c * a) i = c * dig R a i := by
  induction i generalizing a with
  | zero =>
    have h1 : c * (a % R) < R := lt_of_le_of_lt (Nat.mul_le_mul_left c (by simpa [dig_zero] using ha 0)) hc
    have e : c * a = c * (a % R) + R * (c * (a / R)) := by
      conv_lhs => rw [← Nat.mod_add_div a R]
      ring
    rw [dig_zero, dig_zero, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  | succ i ih =>
    have h1 : c * (a % R) < R := lt_of_le_of_lt (Nat.mul_le_mul_left c (by simpa [dig_zero] using ha 0)) hc
    have e : c * a = c * (a % R) + R * (c * (a / R)) := by
      conv_lhs => rw [← Nat.mod_add_div a R]
      ring
    have e2 : c * a / R = c * (a / R) := by
      rw [e, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt h1, zero_add]
    rw [dig_succ, dig_succ, e2]
    exact ih ha.div

theorem Bnd.mul {R A c a : ℕ} (hR : 0 < R) (ha : Bnd R A a) (hc : c * A < R) :
    Bnd R (c * A) (c * a) := fun i => by
  rw [dig_mul hR ha hc]
  exact Nat.mul_le_mul_left c (ha i)

theorem dig_shift_zero {R : ℕ} (a : ℕ) : dig R (R * a) 0 = 0 := by
  simp [dig_zero]

theorem dig_shift_succ {R : ℕ} (hR : 0 < R) (a i : ℕ) : dig R (R * a) (i + 1) = dig R a i := by
  rw [dig_succ, Nat.mul_div_cancel_left _ hR]

/-! ### Packing a list of digits, decoding `n` digits -/

/-- The word of a digit list. -/
def pack (R : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => forceNat (pack R xs) fun v => forceNat (R * v) fun w => x + w

theorem pack_cons (R x : ℕ) (xs : List ℕ) : pack R (x :: xs) = x + R * pack R xs := by
  simp [pack, forceNat_eq]

theorem dig_pack {R : ℕ} (hR : 0 < R) (L : List ℕ) (hL : ∀ x ∈ L, x < R) (i : ℕ) :
    dig R (pack R L) i = L.getD i 0 := by
  induction L generalizing i with
  | nil => simp [pack, dig]
  | cons x xs ih =>
    have hx : x < R := hL x (by simp)
    have hxs : ∀ y ∈ xs, y < R := fun y hy => hL y (by simp [hy])
    cases i with
    | zero => rw [pack_cons, dig_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]; rfl
    | succ i =>
      rw [pack_cons, dig_succ, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hx, zero_add,
        ih hxs i]
      rfl

/-- The first `n` digits of `w` (kernel-strict). -/
def decode (R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, w => forceNat w fun x => (x % R) :: decode R n (x / R)

theorem decode_length (R n w : ℕ) : (decode R n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [decode, forceNat_eq, ih]

theorem decode_getD (R n w i : ℕ) (hi : i < n) : (decode R n w).getD i 0 = dig R w i := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [decode, forceNat_eq, dig_zero]
    | succ i =>
      simp only [decode, forceNat_eq, List.getD_cons_succ]
      rw [ih _ _ (by omega), dig_succ]

theorem decode_getD_ge (R n w i : ℕ) (hi : n ≤ i) : (decode R n w).getD i 0 = 0 := by
  apply List.getD_eq_default
  rw [decode_length]; exact hi

theorem map_getD_zero (f : ℕ → ℕ) (hf : f 0 = 0) (L : List ℕ) (i : ℕ) :
    (L.map f).getD i 0 = f (L.getD i 0) := by
  induction L generalizing i with
  | nil => simp [hf]
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ, ih]

/-- Truncate to `n` digits and reduce every digit modulo `p`. -/
def redw (R p n w : ℕ) : ℕ := pack R ((decode R n w).map (· % p))

theorem dig_redw {R p : ℕ} (hp : 0 < p) (hpR : p ≤ R) (n w i : ℕ) :
    dig R (redw R p n w) i = if i < n then dig R w i % p else 0 := by
  have hR : 0 < R := lt_of_lt_of_le hp hpR
  unfold redw
  rw [dig_pack hR]
  · rw [map_getD_zero (· % p) (by simp) _ i]
    by_cases hi : i < n
    · rw [if_pos hi, decode_getD _ _ _ _ hi]
    · rw [if_neg hi, decode_getD_ge _ _ _ _ (by omega)]; simp
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (Nat.mod_lt _ hp) hpR

theorem bnd_redw {R p : ℕ} (hp : 0 < p) (hpR : p ≤ R) (n w : ℕ) : Bnd R (p - 1) (redw R p n w) := by
  intro i
  rw [dig_redw hp hpR]
  split_ifs
  · have := Nat.mod_lt (dig R w i) hp; omega
  · omega

theorem bnd_pack {R B : ℕ} (hR : 0 < R) (hB : B < R) (L : List ℕ) (hL : ∀ x ∈ L, x ≤ B) :
    Bnd R B (pack R L) := by
  intro i
  rw [dig_pack hR L (fun x hx => lt_of_le_of_lt (hL x hx) hB)]
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-! ### Linear combinations of words -/

/-- `∑ c_j w_j` over a list of (coefficient, word) pairs. -/
def lin : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (c, w) :: t => c * w + lin t

theorem lin_spec {R : ℕ} (hR : 0 < R) (B : ℕ) :
    ∀ L : List (ℕ × ℕ), (∀ cw ∈ L, Bnd R B cw.2) → (L.map Prod.fst).sum * B < R →
      Bnd R ((L.map Prod.fst).sum * B) (lin L) ∧
      ∀ i, dig R (lin L) i = (L.map fun cw => cw.1 * dig R cw.2 i).sum := by
  intro L
  induction L with
  | nil =>
    intro _ _
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp [lin, dig]
    · simp [lin, dig]
  | cons cw t ih =>
    intro hb hs
    obtain ⟨c, w⟩ := cw
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    have hw : Bnd R B w := hb (c, w) (by simp)
    have hbt : ∀ x ∈ t, Bnd R B x.2 := fun x hx => hb x (by simp [hx])
    have hst : (t.map Prod.fst).sum * B < R :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hs
    obtain ⟨ih1, ih2⟩ := ih hbt hst
    have hcB : c * B < R := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hs
    have hcw : Bnd R (c * B) (c * w) := hw.mul hR hcB
    have hsum : c * B + (t.map Prod.fst).sum * B < R := by rw [← add_mul]; exact hs
    refine ⟨?_, fun i => ?_⟩
    · have := hcw.add hR ih1 hsum
      rw [add_mul]
      simpa [lin] using this
    · simp only [lin]
      rw [dig_add hR hcw ih1 hsum, dig_mul hR hw hcB, ih2]

end CatalanCore.GNV.Witness
