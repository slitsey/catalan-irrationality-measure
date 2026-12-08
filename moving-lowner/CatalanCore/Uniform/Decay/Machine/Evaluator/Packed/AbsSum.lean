module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Range

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

private theorem packing_bitwise_split (f : Bool → Bool → Bool) (hf : f false false = false)
    (w a b x y : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    Nat.bitwise f (a+2^w*x) (b+2^w*y) =
      Nat.bitwise f a b + 2^w*Nat.bitwise f x y := by
  have hab : Nat.bitwise f a b < 2^w := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rw [Nat.testBit_bitwise hf]
    have hpow : 2^w ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hpow), Nat.testBit_eq_false_of_lt (hb.trans_le hpow)]
    exact hf
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (Nat.bitwise f a b),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab, Nat.testBit_bitwise hf]
  split <;> rfl

private theorem and_bitwise (a b : ℕ) : Nat.bitwise Bool.and a b = a &&& b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_bitwise (f := Bool.and) (by rfl), Nat.testBit_and]

private theorem xor_bitwise (a b : ℕ) : Nat.bitwise (fun x y => bne x y) a b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_bitwise (f := fun x y => bne x y) (by rfl), Nat.testBit_xor]
private theorem packNat_maps_bitwise {α : Type*} (f : Bool → Bool → Bool)
    (hf : f false false = false) (w : ℕ) (a b : α → ℕ) (cs : List α)
    (ha : ∀ c ∈ cs, a c < 2^w) (hb : ∀ c ∈ cs, b c < 2^w) :
    Nat.bitwise f (packNat (2^w) (cs.map a)) (packNat (2^w) (cs.map b)) =
      packNat (2^w) (cs.map fun c => Nat.bitwise f (a c) (b c)) := by
  induction cs with
  | nil => simp [packNat, Nat.bitwise_zero, hf]
  | cons c cs ih =>
    simp only [List.map_cons, packNat]
    rw [packing_bitwise_split f hf w _ _ _ _ (ha c (by simp)) (hb c (by simp))]
    rw [ih (fun c h => ha c (by simp [h])) (fun c h => hb c (by simp [h]))]

private theorem packNat_maps_add {α : Type*} (b : ℕ) (f g : α → ℕ) (cs : List α) :
    packNat b (cs.map fun c => f c+g c) = packNat b (cs.map f)+packNat b (cs.map g) := by
  induction cs with
  | nil => simp [packNat]
  | cons c cs ih => simp only [List.map_cons, packNat, ih]; ring

private theorem packNat_maps_scale {α : Type*} (b k : ℕ) (f : α → ℕ) (cs : List α) :
    packNat b (cs.map fun c => k*f c) = k*packNat b (cs.map f) := by
  induction cs with
  | nil => simp [packNat]
  | cons c cs ih => simp only [List.map_cons, packNat, ih]; ring

private theorem packNat_constant {α : Type*} (b k : ℕ) (cs : List α) :
    packNat b (cs.map fun _ => k) = k*units b cs.length := by
  induction cs with
  | nil => simp [packNat, units]
  | cons c cs ih => simp only [List.map_cons, packNat, List.length_cons, units, ih]; ring

private theorem xor_complement (n d : ℕ) (hd : d < 2^n) :
    d ^^^ (2^n-1) = 2^n-1-d := by
  have he : 2^n-1-d = 2^n-(d+1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [he, Nat.testBit_two_pow_sub_succ hd]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < n
  · simp [hj]
  · have hpow : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have hz := Nat.testBit_eq_false_of_lt (hd.trans_le hpow)
    simp [hj, hz]

/-- Sum absolute values of all signed slots in a fixed number of whole-integer
operations. Slot width is w+2. U is a geometric-series mask, shared with K2. -/
def packedAbsSum (w s : ℕ) (N : ℤ) : ℕ :=
  let Q : ℕ := 2^w
  let b : ℕ := 2^(w+2)
  let U := fastUnits b s
  let D := (N + (Q : ℤ)*U).toNat
  let neg := U - (D &&& (Q*U))/Q
  let F := (D ^^^ ((2*Q-1)*neg)) + neg
  (F-Q*U) % (b-1)

private theorem signed_bias_eq (b : ℕ) (cs : List ℤ) (q : ℕ)
    (hc : ∀ c ∈ cs, 0 ≤ c + q) :
    (packInt b cs + (q : ℤ)*units b cs.length).toNat =
      packNat b (cs.map fun c => (c+(q : ℤ)).toNat) := by
  have h : (packNat b (cs.map fun c => (c+(q : ℤ)).toNat) : ℤ) =
      packInt b cs + (q : ℤ)*units b cs.length := by
    induction cs with
    | nil => simp [packNat, packInt, units]
    | cons c cs ih =>
      have hc0 := hc c (by simp)
      have hct : ∀ c ∈ cs, 0 ≤ c+q := fun c h => hc c (by simp [h])
      simp only [List.map_cons, packNat, packInt, List.length_cons, units,
        Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.toNat_of_nonneg hc0, ih hct]
      ring
  exact (congrArg Int.toNat h).symm

private theorem packNat_mod_sum (b : ℕ) (ds : List ℕ) (hb : 1 ≤ b) :
    packNat b ds % (b-1) = ds.sum % (b-1) := by
  induction ds with
  | nil => simp [packNat]
  | cons a ds ih =>
    simp only [packNat, List.sum_cons]
    have he : a+b*packNat b ds = (a+packNat b ds)+(b-1)*packNat b ds := by
      have he : b-1+1=b := by omega
      nlinarith
    rw [he, Nat.add_mul_mod_self_left]
    calc
      (a+packNat b ds)%(b-1) = (a%(b-1)+packNat b ds%(b-1))%(b-1) := Nat.add_mod _ _ _
      _ = (a%(b-1)+ds.sum%(b-1))%(b-1) := congrArg (fun r => (a%(b-1)+r)%(b-1)) ih
      _ = (a+ds.sum)%(b-1) := (Nat.add_mod _ _ _).symm

/-- Exact packed l1 readout. The only extra guard is that the coefficient sum
fits in one slot; the global a priori integer mass enforces it. -/
theorem packedAbsSum_exact (w : ℕ) (cs : List ℤ)
    (hc : ∀ c ∈ cs, |c| < (2^w : ℕ))
    (hs : (cs.map Int.natAbs).sum < 2^(w+2)-1) :
    packedAbsSum w cs.length (packInt (2^(w+2)) cs) = (cs.map Int.natAbs).sum := by
  let q : ℕ := 2^w
  let b : ℕ := 2^(w+2)
  let digit : ℤ → ℕ := fun c => (c+(q : ℤ)).toNat
  let neg : ℤ → ℕ := fun c => if c < 0 then 1 else 0
  let pos : ℤ → ℕ := fun c => if c < 0 then 0 else 1
  let U := units b cs.length
  have hq : 0 < q := by dsimp [q]; positivity
  have hb : 1 < b := by dsimp [b]; have := Nat.two_pow_pos w; simp only [pow_add]; omega
  have hb4 : b = 4*q := by dsimp [b,q]; ring
  have h2q : 2*q = 2^(w+1) := by dsimp [q]; ring
  have hbase : (b : ℤ) = 2^(w+2) := by simp [b]
  have hnonneg : ∀ c ∈ cs, 0 ≤ c+(q : ℤ) := by
    intro c h
    have hh := (abs_lt.mp (hc c h)).1
    change -(q : ℤ) < c at hh
    omega
  have hdigit (c : ℤ) (h : c ∈ cs) : (digit c : ℤ) = c+q := by
    exact Int.toNat_of_nonneg (hnonneg c h)
  have hd (c : ℤ) (h : c ∈ cs) : digit c < 2*q := by
    have hh := (abs_lt.mp (hc c h)).2
    change c < (q : ℤ) at hh
    have hh' := hdigit c h
    omega
  have hbit (c : ℤ) (h : c ∈ cs) : digit c &&& q = q*pos c := by
    change digit c &&& 2^w = 2^w*pos c
    rw [Nat.and_two_pow]
    by_cases hn : c < 0
    · have ht : digit c < 2^w := by have := hdigit c h; change digit c < q; omega
      rw [Nat.testBit_eq_false_of_lt ht]
      simp [pos, hn]
    · have ht : 2^w ≤ digit c := by have := hdigit c h; change q ≤ digit c; omega
      have ht' : digit c < 2^(w+1) := by rw [← h2q]; exact hd c h
      rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ht ht']
      simp [pos, hn]
  have hD : (packInt (b : ℤ) cs + (q : ℤ)*U).toNat = packNat b (cs.map digit) :=
    signed_bias_eq b cs q hnonneg
  have hH : packNat b (cs.map digit) &&& (q*U) = q*packNat b (cs.map pos) := by
    have hconst := packNat_constant b q cs
    change packNat b (cs.map fun _ => q) = q*U at hconst
    rw [← hconst]
    have hh := packNat_maps_bitwise Bool.and (by rfl) (w+2) digit (fun _ => q) cs
      (fun c h => (hd c h).trans_le (by omega : 2*q ≤ b))
      (fun _ _ => by change q < b; omega)
    simp only [and_bitwise] at hh
    rw [hh]
    have hmap : cs.map (fun c => digit c &&& q) = cs.map (fun c => q*pos c) := by
      apply List.map_congr_left
      exact hbit
    rw [hmap, packNat_maps_scale]
  have hpn : packNat b (cs.map pos)+packNat b (cs.map neg) = U := by
    rw [← packNat_maps_add]
    have hmap : cs.map (fun c => pos c+neg c) = cs.map (fun _ => 1) := by
      apply List.map_congr_left
      intro c _
      dsimp [pos,neg]
      split <;> rfl
    rw [hmap, packNat_constant]
    simp only [one_mul]
    rfl
  have hneg : U - (packNat b (cs.map digit) &&& (q*U))/q = packNat b (cs.map neg) := by
    rw [hH, Nat.mul_div_cancel_left _ hq]
    omega
  have hxval (c : ℤ) (h : c ∈ cs) :
      (digit c ^^^ ((2*q-1)*neg c))+neg c = q+c.natAbs := by
    by_cases hn : c < 0
    · have hsmall : digit c < 2^(w+1) := by rw [← h2q]; exact hd c h
      simp only [neg, if_pos hn, mul_one]
      rw [h2q, xor_complement (w+1) _ hsmall]
      have habs : (c.natAbs : ℤ) = -c := by rw [Int.natCast_natAbs, abs_of_neg hn]
      have hdc := hdigit c h
      rw [← h2q]
      omega
    · simp only [neg, if_neg hn, mul_zero, Nat.xor_zero, add_zero]
      have habs : (c.natAbs : ℤ) = c := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      have hdc := hdigit c h
      omega
  have hmask : (2*q-1)*packNat b (cs.map neg) = packNat b (cs.map fun c => (2*q-1)*neg c) :=
    (packNat_maps_scale _ _ _ _).symm
  have hxor : (packNat b (cs.map digit) ^^^ ((2*q-1)*packNat b (cs.map neg))) +
        packNat b (cs.map neg) = q*U+packNat b (cs.map Int.natAbs) := by
    rw [hmask]
    have hx := packNat_maps_bitwise (fun a b => bne a b) (by rfl) (w+2)
      digit (fun c => (2*q-1)*neg c) cs
      (fun c h => (hd c h).trans_le (by omega : 2*q ≤ b))
      (by intro c h; dsimp [neg]; split <;> simp <;> omega)
    simp only [xor_bitwise] at hx
    rw [hx, ← packNat_maps_add]
    have hmap : cs.map (fun c => (digit c ^^^ ((2*q-1)*neg c))+neg c) =
        cs.map (fun c => q+c.natAbs) := List.map_congr_left hxval
    rw [hmap, packNat_maps_add, packNat_constant]
  dsimp only [packedAbsSum]
  rw [fastUnits_eq (2^(w+2)) cs.length hb, ← hbase]
  change (((packInt (b : ℤ) cs+(q : ℤ)*U).toNat ^^^
    ((2*q-1)*(U-((packInt (b : ℤ) cs+(q : ℤ)*U).toNat &&& (q*U))/q)))+
    (U-((packInt (b : ℤ) cs+(q : ℤ)*U).toNat &&& (q*U))/q)-q*U)%(b-1) = _
  rw [hD, hneg, hxor, Nat.add_sub_cancel_left, packNat_mod_sum b _ hb.le]
  exact Nat.mod_eq_of_lt hs

end CatalanCore.Uniform.Decay.Machine.Fast.Packing




