module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Complex.Basic

@[expose] public section

/-!# DF05 pw-assemble: the formal Newton recursion for the chart branch

Pure algebra over `ℂ⟦X⟧`. For `F(w) = Σ_{k ≤ D} q_k w^k` with `q_k : ℂ⟦X⟧` and a power series `w` with
`F(w) = 0`: for `j ≥ 1`, writing `y = Σ_{i<j} c_i X^i` (the truncation of `w`),
`[X^j] F(y) + d · c_j = 0` with `d = Σ_k k q_k(0) c_0^{k-1}`. So `c_j` is determined by `c_{<j}` and `d ≠ 0`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open PowerSeries Finset

/-- `F(w) = Σ_{k ≤ D} q_k w^k`. -/
noncomputable def evalSeries (q : ℕ → ℂ⟦X⟧) (D : ℕ) (w : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  ∑ k ∈ range (D + 1), q k * w ^ k

/-- `d = Σ_k k q_k(0) c^{k-1}`: the `w`-derivative of `F` at `(0, c)`. -/
noncomputable def derivConst (q : ℕ → ℂ⟦X⟧) (D : ℕ) (c : ℂ) : ℂ :=
  ∑ k ∈ range (D + 1), (k : ℂ) * constantCoeff (q k) * c ^ (k - 1)

theorem coeff_evalSeries_split (q : ℕ → ℂ⟦X⟧) (D : ℕ) (y r : ℂ⟦X⟧) {j : ℕ} (hj : 1 ≤ j) :
    coeff j (evalSeries q D (y + X ^ j * r)) =
      coeff j (evalSeries q D y) + coeff 0 r * derivConst q D (constantCoeff y) := by
  have hX : constantCoeff (X ^ j : ℂ⟦X⟧) = 0 := by
    simp [map_pow, zero_pow (by omega : j ≠ 0)]
  have key : ∀ k : ℕ, coeff j (q k * (y + X ^ j * r) ^ k) =
      coeff j (q k * y ^ k) +
        coeff 0 r * ((k : ℂ) * constantCoeff (q k) * (constantCoeff y) ^ (k - 1)) := by
    intro k
    set G : ℂ⟦X⟧ := ∑ i ∈ range k, (y + X ^ j * r) ^ i * y ^ (k - 1 - i) with hG
    have hg : G * (X ^ j * r) = (y + X ^ j * r) ^ k - y ^ k := by
      have := geom_sum₂_mul (y + X ^ j * r) y k
      simpa using this
    have hd : q k * (y + X ^ j * r) ^ k = q k * y ^ k + X ^ j * (q k * G * r) := by
      have : (y + X ^ j * r) ^ k = y ^ k + G * (X ^ j * r) := by rw [hg]; ring
      rw [this]; ring
    rw [hd, map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    congr 1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, ← coeff_zero_eq_constantCoeff_apply r]
    have hc : constantCoeff G = (k : ℂ) * (constantCoeff y) ^ (k - 1) := by
      rw [hG, map_sum]
      have : ∀ i ∈ range k, constantCoeff ((y + X ^ j * r) ^ i * y ^ (k - 1 - i)) =
          (constantCoeff y) ^ (k - 1) := by
        intro i hi
        have hi' : i ≤ k - 1 := by have := mem_range.mp hi; omega
        rw [map_mul, map_pow, map_pow, map_add, map_mul, hX, zero_mul, add_zero, ← pow_add]
        congr 1; omega
      rw [Finset.sum_congr rfl this]
      simp
    rw [hc]; ring
  unfold evalSeries derivConst
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact key k
/-- The truncation `Σ_{i<j} c_i X^i`. -/
noncomputable def truncSeries (j : ℕ) (w : ℂ⟦X⟧) : ℂ⟦X⟧ := mk fun i => if i < j then coeff i w else 0

theorem eq_trunc_add_shift (j : ℕ) (w : ℂ⟦X⟧) :
    w = truncSeries j w + X ^ j * mk (fun i => coeff (j + i) w) := by
  ext n
  rw [map_add, truncSeries, coeff_mk, coeff_X_pow_mul']
  by_cases hn : n < j
  · simp [hn]
  · have hn' : j ≤ n := by omega
    rw [if_neg hn, if_pos hn', coeff_mk]
    simp only [zero_add]
    rw [show j + (n - j) = n by omega]

/-- The formal Newton recursion: for a root `w` of `F`, `[X^j] F(w_{<j}) + d c_j = 0` for `j ≥ 1`. -/
theorem newton_step (q : ℕ → ℂ⟦X⟧) (D : ℕ) {w : ℂ⟦X⟧} (hw : evalSeries q D w = 0) {j : ℕ} (hj : 1 ≤ j) :
    coeff j (evalSeries q D (truncSeries j w)) + coeff j w * derivConst q D (coeff 0 w) = 0 := by
  have h1 := coeff_evalSeries_split q D (truncSeries j w) (mk fun i => coeff (j + i) w) hj
  rw [← eq_trunc_add_shift, hw, map_zero] at h1
  have h0 : constantCoeff (truncSeries j w) = coeff 0 w := by
    rw [← coeff_zero_eq_constantCoeff_apply, truncSeries, coeff_mk, if_pos (by omega)]
  rw [h0, coeff_mk, add_zero] at h1
  exact h1.symm

end CatalanCore.Uniform.Decay.Machine.Eval
