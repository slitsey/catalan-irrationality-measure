module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- Little-endian packing. Only the initial coefficient lists use this loop. -/
def packNat (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + b * packNat b l

/-- A repeated unit digit, shared by all range tests of the same length. -/
def units (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => 1 + b * units b s

private theorem and_split (w a b x y : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    (a + 2^w*x) &&& (b + 2^w*y) = (a &&& b) + 2^w*(x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hab : a &&& b < 2^w := Nat.and_lt_two_pow a hb
  simp only [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab, Nat.testBit_and]
  split <;> rfl

private theorem split_eq (w a b x y : ℕ) (ha : a < 2^w) (hb : b < 2^w)
    (he : a + 2^w*x = b + 2^w*y) : a = b ∧ x = y := by
  have hp : 0 < 2^w := by positivity
  have hm := congrArg (· % (2^w)) he
  have hd := congrArg (· / (2^w)) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
  simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb, zero_add] at hd
  exact ⟨hm, hd⟩

private theorem topBit_iff (v d : ℕ) (hd : d < 2^(v+1)) :
    d.testBit v = true ↔ 2^v ≤ d := by
  constructor
  · exact Nat.ge_two_pow_of_testBit
  · intro h
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hd

/-- A single AND inspects the high bit of every digit, with no digit decoding. -/
theorem range_lower (v : ℕ) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 2^(v+1))
    (he : packNat (2^(v+1)) ds &&& (2^v * units (2^(v+1)) ds.length) =
      2^v * units (2^(v+1)) ds.length) :
    ∀ d ∈ ds, 2^v ≤ d := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := hd a (by simp)
    have ht : ∀ d ∈ ds, d < 2^(v+1) := fun d h => hd d (by simp [h])
    have hp : 2^v < 2^(v+1) := by omega
    have hu : 2^v * units (2^(v+1)) (a :: ds).length =
        2^v + 2^(v+1)*(2^v*units (2^(v+1)) ds.length) := by
      simp only [List.length_cons, units]; ring
    simp only [packNat, hu] at he
    rw [and_split (v+1) a (2^v) _ _ ha hp] at he
    obtain ⟨hhead, htail⟩ := split_eq (v+1) _ _ _ _ (Nat.and_lt_two_pow _ hp) hp he
    have hbit : a.testBit v = true := by
      have h := congrArg (fun n => n.testBit v) hhead
      simpa using h
    have hlo := (topBit_iff v a ha).mp hbit
    intro d h
    rcases List.mem_cons.mp h with rfl | h
    · exact hlo
    · exact ih ht htail d h

/-- The complementary single AND certifies that every high bit is clear. -/
theorem range_upper (v : ℕ) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < 2^(v+1))
    (he : packNat (2^(v+1)) ds &&& (2^v * units (2^(v+1)) ds.length) = 0) :
    ∀ d ∈ ds, d < 2^v := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := hd a (by simp)
    have ht : ∀ d ∈ ds, d < 2^(v+1) := fun d h => hd d (by simp [h])
    have hp : 2^v < 2^(v+1) := by omega
    have hu : 2^v * units (2^(v+1)) (a :: ds).length =
        2^v + 2^(v+1)*(2^v*units (2^(v+1)) ds.length) := by
      simp only [List.length_cons, units]; ring
    simp only [packNat, hu] at he
    rw [and_split (v+1) a (2^v) _ _ ha hp] at he
    have hhead : a &&& 2^v = 0 := by omega
    have htail : packNat (2^(v+1)) ds &&& (2^v*units (2^(v+1)) ds.length) = 0 := by
      have hpow : 0 < 2^(v+1) := by positivity
      nlinarith
    have hbit : a.testBit v = false := by
      have h := congrArg (fun n => n.testBit v) hhead
      simpa using h
    have hlo : a < 2^v := by
      by_contra h
      have := (topBit_iff v a ha).mpr (by omega)
      simp_all
    intro d h
    rcases List.mem_cons.mp h with rfl | h
    · exact hlo
    · exact ih ht htail d h

end CatalanCore.Uniform.Decay.Machine.Fast.Packing
