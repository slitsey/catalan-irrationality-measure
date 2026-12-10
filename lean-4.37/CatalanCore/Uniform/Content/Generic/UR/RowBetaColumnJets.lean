module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Function
open scoped fwdDiff

theorem betaFilter_forwardDiff {K : Type*} [CommRing K] (f : ℕ → K) (q b : ℕ) :
    (∑ i ∈ range (q+1), (-1 : K)^i * (q.choose i : K) * f (b+i)) =
      (-1 : K)^q * (Δ_[(1 : ℕ)]^[q] f) b := by
  rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hiq : i ≤ q := by simpa using mem_range.mp hi
  have hsign : (-1 : K)^q * (-1 : K)^(q-i) = (-1 : K)^i := by
    calc
      _ = (-1 : K)^(q-i+i) * (-1 : K)^(q-i) := by rw [Nat.sub_add_cancel hiq]
      _ = ((-1 : K)^(q-i) * (-1 : K)^(q-i)) * (-1 : K)^i := by rw [pow_add]; ring
      _ = _ := by rw [← mul_pow]; simp
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    nsmul_eq_mul, Nat.cast_id, mul_one]
  rw [← hsign]
  ring

/-- In characteristic `p` the `p`th forward difference is one full
tooth shift. -/
theorem betaForwardDiff_prime {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    (Δ_[(1 : ℕ)]^[p] : (ℕ → ZMod p) → _) = Δ_[p] := by
  funext f y
  rw [fwdDiff_iter_eq_sum_shift, sum_range_succ]
  have hodd : Odd p := hp.out.odd_of_ne_two hp₂
  have hsum : (∑ k ∈ range p, ((-1 : ℤ) ^ (p-k) * p.choose k) • f (y + k • (1 : ℕ))) =
      -f y := by
    rw [sum_eq_single 0]
    · simp [hodd.neg_one_pow]
    · intro k hk hn
      have hd := hp.out.dvd_choose_self hn (mem_range.mp hk)
      have hc : (p.choose k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      simp [zsmul_eq_mul, hc]
    · simp [hp.out.pos]
  rw [hsum]
  simp [fwdDiff, sub_eq_add_neg, add_comm]

theorem betaForwardDiff_split {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (q : ℕ) (f : ℕ → ZMod p) :
    Δ_[(1 : ℕ)]^[q] f = Δ_[(1 : ℕ)]^[q % p] (Δ_[p]^[q / p] f) := by
  conv_lhs => rw [← Nat.mod_add_div q p, iterate_add_apply, iterate_mul, betaForwardDiff_prime hp₂]

/-- When the `m`th difference vanishes on a length-`n` window, the
original `n+m` consecutive values have the truncated Newton expansion. -/
theorem betaNewton_window {K : Type*} [CommRing K] (f : ℕ → K) (b m n : ℕ)
    (hz : ∀ j < n, Δ_[(1 : ℕ)]^[m] f (b+j) = 0) {i : ℕ} (hi : i < n+m) :
    f (b+i) = ∑ k ∈ range m, (i.choose k : K) * (Δ_[(1 : ℕ)]^[k] f) b := by
  have hdiff (k : ℕ) (hk : m ≤ k) (hi' : k ≤ i) : Δ_[(1 : ℕ)]^[k] f b = 0 := by
    have he : k = k-m+m := by omega
    rw [he, iterate_add_apply, fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro j hj
    have hj' : j < n := by have := mem_range.mp hj; omega
    simpa [hz j hj']
  calc
    f (b+i) = ∑ k ∈ range (i+1), (i.choose k : K) * (Δ_[(1 : ℕ)]^[k] f) b := by
      simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using shift_eq_sum_fwdDiff_iter (1 : ℕ) f i b
    _ = ∑ k ∈ range (max (i+1) m), (i.choose k : K) * (Δ_[(1 : ℕ)]^[k] f) b := by
      apply sum_subset (range_mono (le_max_left _ _))
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega), Nat.cast_zero, zero_mul]
    _ = _ := by
      symm
      apply sum_subset (range_mono (le_max_right _ _))
      intro k _ hk
      have hm : m ≤ k := by simp only [mem_range] at hk; omega
      by_cases hi' : k ≤ i
      · rw [hdiff k hm hi', mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

end CatalanCore.Uniform.Content.Generic.UR
