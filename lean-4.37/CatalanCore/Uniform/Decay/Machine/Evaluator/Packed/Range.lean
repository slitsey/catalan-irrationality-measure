module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Bits

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- Signed evaluation at the packing base. -/
def packInt (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + b * packInt b l

/-- Constant-cost geometric-series mask construction. -/
def fastUnits (b s : ℕ) : ℕ := (b^s - 1) / (b - 1)

private theorem units_mul (b s : ℕ) (hb : 1 ≤ b) :
    units b s * (b - 1) + 1 = b^s := by
  induction s with
  | zero => simp [units]
  | succ s ih =>
    simp only [units, pow_succ]
    have h : b - 1 + 1 = b := by omega
    nlinarith

 theorem fastUnits_eq (b s : ℕ) (hb : 1 < b) : fastUnits b s = units b s := by
  have h := units_mul b s hb.le
  unfold fastUnits
  have he : b^s - 1 = units b s * (b - 1) := by omega
  rw [he, Nat.mul_div_cancel _ (by omega : 0 < b - 1)]

private theorem packInt_map_add (b z : ℤ) (cs : List ℤ) (hbase : 0 ≤ b) :
    packInt b (cs.map (· + z)) = packInt b cs + z * (units b.toNat cs.length : ℤ) := by
  have hb : (b.toNat : ℤ) = b := by
    -- This helper is only used for positive packing bases.
    omega
  induction cs with
  | nil => simp [packInt, units]
  | cons c cs ih =>
    simp only [List.map_cons, List.length_cons, packInt, units, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, hb, ih]
    ring

private theorem packInt_toNat (b : ℕ) (cs : List ℤ) (hc : ∀ c ∈ cs, 0 ≤ c) :
    (packInt b cs).toNat = packNat b (cs.map Int.toNat) := by
  have he : (packNat b (cs.map Int.toNat) : ℤ) = packInt b cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hc0 := hc c (by simp)
      have hct : ∀ c ∈ cs, 0 ≤ c := fun c h => hc c (by simp [h])
      simp only [List.map_cons, packNat, packInt, Nat.cast_add, Nat.cast_mul,
        Int.toNat_of_nonneg hc0, ih hct]
  exact (congrArg Int.toNat he).symm

private theorem biased_pack (b : ℕ) (cs : List ℤ) (z : ℤ)
    (hz : ∀ c ∈ cs, 0 ≤ c + z) :
    (packInt b cs + z * (units b cs.length : ℤ)).toNat =
      packNat b (cs.map fun c => (c+z).toNat) := by
  have he := packInt_map_add (b : ℤ) z cs (by positivity)
  simp only [Int.toNat_natCast] at he
  rw [← he, packInt_toNat]
  · simp only [List.map_map, Function.comp_def]
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact hz c hc

/-- K2: two bit-mask tests certify every signed coefficient simultaneously.
The exponent w here counts the magnitude bits; each slot has w+2 bits. -/
def checkRange (w s : ℕ) (N : ℤ) (M : ℕ) : Bool :=
  let Q := 2^w
  let U := fastUnits (2^(w+2)) s
  let T := 2^(w+1) * U
  let lo := (N + (2*(Q : ℤ) + M) * U).toNat
  let hi := (N + (2*(Q : ℤ) - 1 - M) * U).toNat
  decide (lo &&& T = T ∧ hi &&& T = 0)

theorem checkRange_sound (w : ℕ) (cs : List ℤ) (M : ℕ)
    (hc : ∀ c ∈ cs, |c| < (2^w : ℕ)) (hM : M < 2^w)
    (h : checkRange w cs.length (packInt (2^(w+2)) cs) M = true) :
    ∀ c ∈ cs, |c| ≤ (M : ℤ) := by
  have hb : 1 < 2^(w+2) := by
    have hp : 0 < 2^w := by positivity
    simp only [pow_add] ; omega
  have hU := fastUnits_eq (2^(w+2)) cs.length hb
  simp only [checkRange, hU] at h
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hc
  let q : ℤ := 2^w
  have hq : 0 < q := by dsimp [q]; positivity
  have hm : (M : ℤ) < q := by dsimp [q]; exact_mod_cast hM
  have hqcast : ((2^w : ℕ) : ℤ) = q := by simp [q]
  have hb4 : (2^(w+2) : ℕ) = 4 * 2^w := by ring
  have ht2 : (2^(w+1) : ℕ) = 2 * 2^w := by ring
  have hlo0 : ∀ c ∈ cs, 0 ≤ c + (2*q+M) := by
    intro c h
    have := abs_lt.mp (hc c h)
    change -q < c ∧ c < q at this
    omega
  have hhi0 : ∀ c ∈ cs, 0 ≤ c + (2*q-1-M) := by
    intro c h
    have := abs_lt.mp (hc c h)
    change -q < c ∧ c < q at this
    omega
  have hblo := biased_pack (2^(w+2)) cs (2*q+M) hlo0
  have hbhi := biased_pack (2^(w+2)) cs (2*q-1-M) hhi0
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hblo hbhi
  rw [hblo] at hlo
  rw [hbhi] at hhi
  have hloBound : ∀ d ∈ (cs.map fun c => (c+(2*q+M)).toNat), d < 2^((w+1)+1) := by
    intro d hd
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hd
    have hcg := abs_lt.mp (hc c hc')
    have he := Int.toNat_of_nonneg (hlo0 c hc')
    change -q < c ∧ c < q at hcg
    have hfour : (2^((w+1)+1) : ℕ) = 4 * 2^w := by ring
    rw [hfour]
    omega
  have hhiBound : ∀ d ∈ (cs.map fun c => (c+(2*q-1-M)).toNat), d < 2^((w+1)+1) := by
    intro d hd
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hd
    have hcg := abs_lt.mp (hc c hc')
    have he := Int.toNat_of_nonneg (hhi0 c hc')
    change -q < c ∧ c < q at hcg
    have hfour : (2^((w+1)+1) : ℕ) = 4 * 2^w := by ring
    rw [hfour]
    omega
  have hlow := range_lower (w+1) _ hloBound (by simpa only [List.length_map] using hlo)
  have hupp := range_upper (w+1) _ hhiBound (by simpa only [List.length_map] using hhi)
  intro c hc'
  have hl := hlow (c+(2*q+M)).toNat (List.mem_map.mpr ⟨c,hc',rfl⟩)
  have hu := hupp (c+(2*q-1-M)).toNat (List.mem_map.mpr ⟨c,hc',rfl⟩)
  have hel := Int.toNat_of_nonneg (hlo0 c hc')
  have heu := Int.toNat_of_nonneg (hhi0 c hc')
  rw [ht2] at hl hu
  apply abs_le.mpr
  constructor <;> omega

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


