module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Series

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

/-- Common-denominator moments: all divisions and sums in the loop are integral. -/
def momentNumerator (D : ℕ) : List (ℤ × ℤ) → ℕ → ℤ × ℤ
  | [], _ => (0, 0)
  | a :: l, k =>
    let w : ℤ := (D / (k + 1) : ℕ) * ((1 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1))
    let s := momentNumerator D l (k + 1)
    (a.1 * w + s.1, a.2 * w + s.2)

private theorem momentNumerator_eq (B N : ℕ) (l : List (ℤ × ℤ)) (k : ℕ) (hk : k + l.length ≤ N) :
    moments B l k (-1) 1 =
      ((momentNumerator N.factorial l k).1 / ((2 ^ B : ℕ) * N.factorial : ℚ),
       (momentNumerator N.factorial l k).2 / ((2 ^ B : ℕ) * N.factorial : ℚ)) := by
  induction l generalizing k with
  | nil => simp [moments, momentNumerator]
  | cons a l ih =>
    have hkn : k + 1 ≤ N := by simp only [List.length_cons] at hk; omega
    have hd : k + 1 ∣ N.factorial := Nat.dvd_factorial (by omega) hkn
    have hc : ((N.factorial / (k + 1) : ℕ) : ℚ) = (N.factorial : ℚ) / (k + 1) :=
      by simpa using (Nat.cast_div_charZero (K := ℚ) hd)
    have htail : k + 1 + l.length ≤ N := by simp only [List.length_cons] at hk; omega
    have hD : (N.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    have hpow : ((2 ^ B : ℕ) : ℚ) ≠ 0 := by positivity
    have hkp : (k + 1 : ℚ) ≠ 0 := by positivity
    simp only [moments, ih _ htail, momentNumerator, gadd, gscale, coefficient]
    ext <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one,
        Int.cast_neg, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] <;>
      rw [hc] <;> field_simp <;> ring

def exactIntegral (B : ℕ) (l : List (ℤ × ℤ)) : Gaussian :=
  let D := l.length.factorial
  let s := momentNumerator D l 0
  (s.1 / ((2 ^ B : ℕ) * D : ℚ), s.2 / ((2 ^ B : ℕ) * D : ℚ))

theorem exactIntegral_eq (B : ℕ) (l : List (ℤ × ℤ)) :
    exactIntegral B l = moments B l 0 (-1) 1 := by
  exact (momentNumerator_eq B l.length l 0 (by omega)).symm

private theorem moments_swap (B : ℕ) (l : List (ℤ × ℤ)) (k : ℕ) (a b : ℚ) :
    moments B l k b a = gneg (moments B l k a b) := by
  induction l generalizing k with
  | nil => simp [moments, gneg]
  | cons c l ih =>
    simp only [moments, ih, gadd, gscale, gneg]
    ext <;> simp only <;> ring

def rawIntegral (f : Fast.Piece) (a : ℚ) : Gaussian :=
  gscale (if (a - f.t₀) / f.h = -1 then f.h else -f.h) (exactIntegral f.B f.G)

theorem rawIntegral_sound (f : Fast.Piece) (a b : ℚ) (hh : f.h ≠ 0)
    (hnorm : ((a - f.t₀) / f.h = -1 ∧ (b - f.t₀) / f.h = 1) ∨
      ((a - f.t₀) / f.h = 1 ∧ (b - f.t₀) / f.h = -1)) :
    (∫ t in (a : ℝ)..b, Fast.polyAt f.B f.G ((t - f.t₀) / f.h)) = toC (rawIntegral f a) := by
  rw [integral_affine _ _ _ _ _ _ hh]
  rcases hnorm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp [rawIntegral, ha, hb, exactIntegral_eq]
  · have hne : (a - f.t₀) / f.h ≠ -1 := by rw [ha]; norm_num
    simp only [rawIntegral]
    rw [if_neg hne, ha, hb, exactIntegral_eq, moments_swap f.B f.G 0 (-1) 1]
    congr 1
    ext <;> simp [gscale, gneg]

end CatalanCore.Uniform.Decay.Machine.Guess
