module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Steps
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.FiniteChain

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open scoped BigOperators

/-- The fixed-coupling chain estimate is uniform on the easy arc and disc. -/
theorem uniform_chain (W N : ℕ) (D : ℕ → ℕ → ℂ → ℂ → ℂ) (Γ : ℕ → ℝ)
    (δ ε θ L C : ℝ) (hδ : 0 ≤ δ)
    (hnext : ∀ j t k, D j W t k = D (j + 1) 0 t k)
    (hbase : ∀ φ ∈ Set.Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ 1 →
      ‖D N 0 (Complex.exp (φ * Complex.I)) k‖ ≤ C)
    (hstep : ∀ l ≥ N, ∀ φ ∈ Set.Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * l) → ∀ i < W,
        ‖D l (i + 1) (Complex.exp (φ * Complex.I)) k‖ ≤
          Real.exp ((Γ i + ε) * l) * ‖D l i (Complex.exp (φ * Complex.I)) k‖)
    (j : ℕ) (hj : N ≤ j) (φ : ℝ) (hφ : φ ∈ Set.Icc θ (θ + L))
    (k : ℂ) (hk : ‖k‖ ≤ Real.exp (-δ * j)) :
    ‖D j 0 (Complex.exp (φ * Complex.I)) k‖ ≤ C *
      Real.exp (((∑ i ∈ Finset.range W, Γ i) + W * ε) / 2 *
        ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N))) := by
  have hk1 : ‖k‖ ≤ 1 := by
    apply hk.trans
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (Nat.cast_nonneg j)
  have hh := finite_chain N (fun l => D l 0 (Complex.exp (φ * Complex.I)) k)
    ((∑ i ∈ Finset.range W, Γ i) + W * ε) j hj (fun l hl hlj => by
      have hkl := coupling_mono hδ (Nat.le_of_lt hlj) hk
      simpa only [hnext] using steps_bound W l
        (fun i => D l i (Complex.exp (φ * Complex.I)) k) Γ ε
        (hstep l hl φ hφ k hkl))
  exact hh.trans (mul_le_mul_of_nonneg_right (hbase φ hφ k hk1) (Real.exp_pos _).le)

end CatalanCore.Uniform.Decay.Machine.RH.Hard
