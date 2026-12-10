module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

def betaPoleDensity (S : BetaScheme) (x : ℚ) : ℚ :=
  if x > S.Hdeg then 0 else
  if 2 * x ≤ S.Hdeg then
    2 * S.n - max 0 (min (min x (S.L - x)) S.A - max S.b (S.Hdeg - 2 * x) - S.q)
  else
    let low := max 0 (min S.A (S.L - x) - S.b)
    let high := max 0 (min x S.L - max S.b (S.Hdeg - x))
    let remaining := S.L - S.b - low - high
    let excess := max 0 (min S.b (S.Hdeg - x) - max 0 (S.L - x))
    min (2 * S.n) (min (S.n + remaining) (2 * remaining + low + excess))

def betaGainCut (S : BetaScheme) : ℚ := min ((S.n + S.q - S.g + S.h) / 2) S.n

theorem betaPoleDensity_above (S : BetaScheme) {x : ℚ} (hx : S.Hdeg < x) :
    betaPoleDensity S x = 0 := by simp [betaPoleDensity, hx]

theorem betaPoleDensity_on_gain (S : BetaScheme) (hS : S.Covers) {x : ℚ}
    (hx : x ≤ betaGainCut S) : betaPoleDensity S x = 2 * S.n := by
  have ht := hx.trans (min_le_left ((S.n + S.q - S.g + S.h) / 2) S.n)
  have hshape : S.Hdeg - S.A + S.q = S.n + S.q - S.g + S.h := by
    simp only [BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L, BetaScheme.A]
    ring
  have hrow : S.A ≤ S.Hdeg - 2 * x + S.q := by linarith
  have hsize : 2 * x ≤ S.Hdeg := by
    have hnon : 0 ≤ S.b + 2 * S.g := by
      rcases hS with ⟨_, hb, _, hg, _⟩
      linarith
    have e : S.Hdeg - (S.n + S.q - S.g + S.h) = S.b + 2 * S.g := by
      simp only [BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L]
      ring
    linarith
  have hH : 0 ≤ S.Hdeg := by
    rcases hS with ⟨hn, hb, hq, hg, hh, _, _⟩
    simp only [BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L]
    linarith
  rw [betaPoleDensity, if_neg (show ¬S.Hdeg < x by linarith), if_pos hsize]
  have hi := min_le_right (min x (S.L - x)) S.A
  have hj := le_max_right S.b (S.Hdeg - 2 * x)
  rw [max_eq_left (show min (min x (S.L - x)) S.A - max S.b (S.Hdeg - 2 * x) - S.q ≤ 0 by linarith),
    sub_zero]

/-- GC12. The J interval has at least one more lattice point than
the column degree when the inverse prime scale is at least `1/n`. -/
theorem betaRegularity (S : BetaScheme) {y s : ℚ} (hy : 1 ≤ S.n * y) :
    ⌊S.q * y⌋ + 1 ≤ ⌈S.L * y - s⌉ - ⌈S.b * y - s⌉ := by
  have hL := Int.le_ceil (S.L * y - s)
  have hb := Int.ceil_lt_add_one (S.b * y - s)
  have hq := Int.floor_le (S.q * y)
  have hsum : S.L * y = S.n * y + S.b * y + S.q * y := by
    simp only [BetaScheme.L, add_mul]
  have hpos : 0 < (⌈S.L * y - s⌉ : ℚ) - (⌈S.b * y - s⌉ : ℚ) - (⌊S.q * y⌋ : ℚ) := by
    linarith
  have hz : (0 : ℤ) < ⌈S.L * y - s⌉ - ⌈S.b * y - s⌉ - ⌊S.q * y⌋ := by exact_mod_cast hpos
  omega

end CatalanCore.Uniform.Content.Generic.UR
