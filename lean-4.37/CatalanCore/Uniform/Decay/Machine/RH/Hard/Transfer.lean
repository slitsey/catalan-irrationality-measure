module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Coordinates
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Coupling
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Disc

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

/-- First transfer in the distance variable, using only absence of roots. -/
theorem distance_bound (p : MvPolynomial (Fin 3) ℂ) (m : ℕ)
    (hp : p.degreeOf 2 ≤ m) (t k d : ℂ) (R H : ℝ)
    (h0 : ‖MvPolynomial.eval ![t, k, 0] p‖ ≤ H)
    (hz : ∀ z : ℂ, ‖z‖ ≤ R → MvPolynomial.eval ![t, k, z] p ≠ 0)
    (hd : ‖d‖ ≤ R) :
    ‖MvPolynomial.eval ![t, k, d] p‖ ≤ (2 : ℝ) ^ m * H := by
  obtain ⟨q, hq, he⟩ := polynomial_in_d p t k
  have hzq : ∀ z : ℂ, ‖z‖ ≤ R → q.eval z ≠ 0 := by
    simpa only [he] using hz
  have h := disc_bound q R d hzq hd
  rw [he d, he 0] at h
  apply h.trans
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hq.trans hp))
    h0 (norm_nonneg _) (by positivity)

/-- Extend a bound successively in the arc multiplier and the coupling. -/
theorem parameter_bound (p : MvPolynomial (Fin 3) ℂ) (m : ℕ)
    (hp : ∀ i, p.degreeOf i ≤ m) (θ ℓ r H : ℝ)
    (hℓ : 0 < ℓ) (hπ : ℓ ≤ Real.pi) (hr : 0 < r) (hr1 : r ≤ 1) (hH : 0 ≤ H)
    (d t₀ k₀ : ℂ)
    (hb : ∀ φ ∈ Set.Icc θ (θ + ℓ), ∀ k : ℂ, ‖k‖ ≤ r →
      ‖MvPolynomial.eval ![Complex.exp (φ * Complex.I), k, d] p‖ ≤ H) :
    ‖MvPolynomial.eval ![t₀, k₀, d] p‖ ≤
      (m + 1) * ((m + 1) * H *
        ((‖t₀‖ + 1) * (Real.pi / (2 * ℓ)) * (m + 1)) ^ m) *
      (((‖k₀‖ + 1) * (Real.pi / 2) * (m + 1)) / r) ^ m := by
  have ht (k : ℂ) (hk : ‖k‖ ≤ r) :
      ‖MvPolynomial.eval ![t₀, k, d] p‖ ≤
        (m + 1) * H * ((‖t₀‖ + 1) * (Real.pi / (2 * ℓ)) * (m + 1)) ^ m := by
    obtain ⟨q, hq, he⟩ := polynomial_in_t p k d
    have hh := arc_bound θ ℓ H hℓ hπ hH m q (hq.trans (hp 0))
      (fun φ hφ => by rw [he]; exact hb φ hφ k hk) t₀
    simpa only [he] using hh
  obtain ⟨q, hq, he⟩ := polynomial_in_k p t₀ d
  have hh := coupling_bound r ((m + 1) * H * ((‖t₀‖ + 1) * (Real.pi / (2 * ℓ)) * (m + 1)) ^ m) hr hr1 (by positivity) m q (hq.trans (hp 1))
    (fun k hk => by rw [he]; exact ht k hk) k₀
  simpa only [he] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Hard

