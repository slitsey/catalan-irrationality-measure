module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

private theorem dvd_lcmFold_seed {α : Type} (f : α → ℕ) (xs : List α) (d : ℕ) :
    d ∣ xs.foldl (fun z x => z.lcm (f x)) d := by
  induction xs generalizing d with
  | nil => exact dvd_refl d
  | cons x xs ih =>
    exact (Nat.dvd_lcm_left d (f x)).trans (ih (d.lcm (f x)))

private theorem dvd_lcmFold_of_mem {α : Type} (f : α → ℕ) (xs : List α) (d : ℕ)
    (x : α) (hx : x ∈ xs) : f x ∣ xs.foldl (fun z x => z.lcm (f x)) d := by
  induction xs generalizing d with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact (Nat.dvd_lcm_right d (f x)).trans (dvd_lcmFold_seed f ys (d.lcm (f x)))
    · exact ih (d.lcm (f y)) ht

theorem dvd_affineLcmRange {i n : ℕ} (hi : 0 < i) (hn : i ≤ n) :
    i ∣ affineLcmRange n := by
  have h : i - 1 ∈ List.range n := List.mem_range.mpr (by omega)
  have hd := dvd_lcmFold_of_mem (· + 1) (List.range n) 1 (i - 1) h
  simpa only [Nat.sub_add_cancel hi, affineLcmRange] using hd

private theorem affineWeightDen_seed (ts : List AffineTerm) (d : ℕ) :
    d ∣ ts.foldl (fun z t => (z.lcm t.weight.1.den).lcm t.weight.2.den) d := by
  induction ts generalizing d with
  | nil => exact dvd_refl d
  | cons t ts ih =>
    exact (Nat.dvd_lcm_left d t.weight.1.den).trans
      ((Nat.dvd_lcm_left (d.lcm t.weight.1.den) t.weight.2.den).trans (ih _))

private theorem affineWeightDen_dvd (ts : List AffineTerm) (t : AffineTerm) (h : t ∈ ts)
    (d : ℕ) : t.weight.1.den ∣ ts.foldl (fun z t => (z.lcm t.weight.1.den).lcm t.weight.2.den) d ∧
      t.weight.2.den ∣ ts.foldl (fun z t => (z.lcm t.weight.1.den).lcm t.weight.2.den) d := by
  induction ts generalizing d with
  | nil => simp at h
  | cons a ts ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · have hr := affineWeightDen_seed ts ((d.lcm t.weight.1.den).lcm t.weight.2.den)
      exact ⟨(Nat.dvd_lcm_right d t.weight.1.den).trans
          ((Nat.dvd_lcm_left (d.lcm t.weight.1.den) t.weight.2.den).trans hr),
        (Nat.dvd_lcm_right (d.lcm t.weight.1.den) t.weight.2.den).trans hr⟩
    · exact ih ht ((d.lcm a.weight.1.den).lcm a.weight.2.den)

theorem affineWeight_den_dvd (ts : List AffineTerm) (t : AffineTerm) (ht : t ∈ ts) :
    t.weight.1.den ∣ affineWeightDenominator ts ∧ t.weight.2.den ∣ affineWeightDenominator ts :=
  affineWeightDen_dvd ts t ht 1

private theorem affine_natDiv_cast {a b : ℕ} (hb : 0 < b) (hd : b ∣ a) :
    ((a / b : ℕ) : ℚ) = (a : ℚ) / (b : ℚ) := by
  apply (eq_div_iff (show (b : ℚ) ≠ 0 from by exact_mod_cast hb.ne')).mpr
  exact_mod_cast Nat.div_mul_cancel hd

private theorem affine_scaled_weight (c : ℚ) (dh : ℕ) (hc : c.den ∣ dh) :
    (((c.num * (dh / c.den : ℕ) : ℤ)) : ℚ) = (dh : ℚ) * c := by
  rw [Int.cast_mul, Int.cast_natCast, affine_natDiv_cast c.den_pos hc]
  calc
    _ = (dh : ℚ) * ((c.num : ℚ) / (c.den : ℚ)) := by ring
    _ = _ := by rw [Rat.num_div_den]

private theorem affine_phase_factor (s : ℚ) (hs : 0 < s) (k : ℕ) :
    ((s.den * k + s.num.natAbs : ℕ) : ℚ) = (s.den : ℚ) * ((k : ℚ) + s) := by
  have hNum : 0 ≤ s.num := by exact Rat.num_nonneg.mpr hs.le
  have habs : (s.num.natAbs : ℚ) = (s.num : ℚ) := by
    calc
      (s.num.natAbs : ℚ) = ((s.num.natAbs : ℤ) : ℚ) := by simp
      _ = _ := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hNum)
  have hDen : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hS : (s.num : ℚ) = s * (s.den : ℚ) := (div_eq_iff hDen).mp (Rat.num_div_den s)
  rw [Nat.cast_add, Nat.cast_mul, habs, hS]
  ring

/-- The fixed integer multiplier encodes a rational pole digit exactly after
clearing its pole denominator and the affine source coefficient denominator. -/
theorem affine_scaled_pole_digit (s c : ℚ) (hs : 0 < s) (k r d dh : ℕ)
    (hc : c.den ∣ dh) (hf : (s.den * k + s.num.natAbs) ^ r ∣ d) :
    (((((d / ((s.den * k + s.num.natAbs) ^ r) : ℕ) * s.den ^ r : ℕ) : ℤ) *
      (c.num * (dh / c.den : ℕ) : ℤ) : ℤ) : ℚ) =
      (d : ℚ) * (dh : ℚ) * (c / ((k : ℚ) + s) ^ r) := by
  let f := s.den * k + s.num.natAbs
  have hf' : 0 < f := by
    have h : (0 : ℚ) < (f : ℚ) := by
      rw [affine_phase_factor s hs k]
      exact mul_pos (by exact_mod_cast s.den_pos)
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hs)
    exact_mod_cast h
  have hDen : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hK : (k : ℚ) + s ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hs).ne'
  change (((((d / f ^ r : ℕ) * s.den ^ r : ℕ) : ℤ) *
    (c.num * (dh / c.den : ℕ) : ℤ) : ℤ) : ℚ) = _
  rw [Int.cast_mul, affine_scaled_weight c dh hc, Int.cast_natCast, Nat.cast_mul,
    affine_natDiv_cast (pow_pos hf' r) hf]
  simp only [Nat.cast_pow, f, affine_phase_factor s hs k, mul_pow]
  field_simp [hDen, hK] <;> ring

/-- The bounded pole prefix in the counted class uses only integers in the
common LCM range, so the same scale works for value and derivative digits. -/
theorem affinePoleFactor_pow_dvd (s : ℚ) (hs : 0 < s) (hs' : s ≤ 1)
    (q n b k r : ℕ) (hDen : s.den ≤ q) (hk : k < n) (hr : r = 1 ∨ r = 2) :
    (s.den * k + s.num.natAbs) ^ r ∣
      (affineLcmRange (q * n)) ^ 2 * affineLcmRange b := by
  have hpos : 0 < s.den * k + s.num.natAbs := by
    have h : (0 : ℚ) < ((s.den * k + s.num.natAbs : ℕ) : ℚ) := by
      rw [affine_phase_factor s hs k]
      positivity
    exact_mod_cast h
  have hnum : s.num.natAbs ≤ s.den := by
    have h : (s.num.natAbs : ℚ) = (s.den : ℚ) * s := by
      simpa using affine_phase_factor s hs 0
    have h' : (s.num.natAbs : ℚ) ≤ (s.den : ℚ) := by
      rw [h]
      exact mul_le_of_le_one_right (by positivity) hs'
    exact_mod_cast h'
  have hle : s.den * k + s.num.natAbs ≤ q * n := by
    calc
      _ ≤ s.den * k + s.den := Nat.add_le_add_left hnum _
      _ = s.den * (k + 1) := (Nat.mul_succ _ _).symm
      _ ≤ q * n := Nat.mul_le_mul hDen (Nat.succ_le_of_lt hk)
  have hd := dvd_affineLcmRange hpos hle
  rcases hr with rfl | rfl
  · simp only [pow_one, pow_two]
    exact hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  · exact (pow_dvd_pow_of_dvd hd 2).trans (dvd_mul_right _ _)

#print axioms dvd_affineLcmRange
#print axioms affineWeight_den_dvd
#print axioms affine_scaled_pole_digit

end CatalanCore.Uniform.Content.Generic.UR
