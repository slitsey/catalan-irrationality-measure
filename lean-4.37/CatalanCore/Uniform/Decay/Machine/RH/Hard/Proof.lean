module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Seed
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.UniformChain
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Transfer
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.InterpolationCost

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open Filter Topology Set
open scoped BigOperators

theorem rh_decay_proof (W n : ℕ) (D : ℕ → ℕ → ℂ → ℂ → ℂ) (E : ℕ → ℂ → ℂ → ℂ → ℂ) (Γ : ℕ → ℝ) (ρ : ℝ)
    (hnext : ∀ j t k, D j W t k = D (j + 1) 0 t k) (hE : ∀ j t k, E j t k 0 = D j 0 t k)
    (hpoly : ∀ j, ∃ p : MvPolynomial (Fin 3) ℂ, (∀ i, p.degreeOf i ≤ n * j) ∧ ∀ t k d, MvPolynomial.eval ![t, k, d] p = E j t k d)
    (hsolved : ∀ δ > (0 : ℝ), ∃ θ L : ℝ, 0 < L ∧ ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      (∀ i < W, D j i (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ‖D j (i + 1) (Complex.exp (φ * Complex.I)) k‖ ≤ Real.exp ((Γ i + ε) * j) * ‖D j i (Complex.exp (φ * Complex.I)) k‖) ∧
      ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) → E j (Complex.exp (φ * Complex.I)) k d ≠ 0) (t₀ k₀ : ℂ) :
    ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) →
      ‖E j t₀ k₀ d‖ ≤ Real.exp (((∑ i ∈ Finset.range W, Γ i) / 2 + ε) * (j : ℝ) ^ 2) := by
  classical
  intro ε hε
  let δ := ε / (4 * (n + 1))
  let ε' := ε / (4 * (W + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨θ, L, hL, hs⟩ := hsolved δ hδ
  let ℓ := min L Real.pi
  have hℓ : 0 < ℓ := lt_min hL Real.pi_pos
  have hℓL : ℓ ≤ L := min_le_left _ _
  have hℓπ : ℓ ≤ Real.pi := min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs ε' hε')
  obtain ⟨pN, hpN, heN⟩ := hpoly N
  obtain ⟨C, hC, hCb⟩ := seed_bound pN
  have hbase : ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ, ‖k‖ ≤ 1 →
      ‖D N 0 (Complex.exp (φ * Complex.I)) k‖ ≤ C := by
    intro φ _ k hk
    rw [← hE, ← heN]
    apply hCb
    intro i
    fin_cases i <;> simp [Complex.norm_exp_ofReal_mul_I, hk]
  let A := (∑ i ∈ Finset.range W, Γ i) + W * ε'
  let B := A / 2 + ε / 4
  have hchain (j : ℕ) (hj : N ≤ j) (φ : ℝ) (hφ : φ ∈ Icc θ (θ + L))
      (k : ℂ) (hk : ‖k‖ ≤ Real.exp (-δ * j)) :
      ‖D j 0 (Complex.exp (φ * Complex.I)) k‖ ≤
        C * Real.exp (A / 2 * ((j : ℝ) ^ 2 - j - ((N : ℝ) ^ 2 - N))) := by
    apply uniform_chain W N D Γ δ ε' θ L C hδ.le hnext hbase
      (fun l hl φ hφ k hk i hi => ((hN l hl φ hφ k hk).1 i hi).2) j hj φ hφ k hk
  let a := (‖t₀‖ + 1) * (Real.pi / (2 * ℓ))
  let b := (‖k₀‖ + 1) * (Real.pi / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hnδ : (n : ℝ) * δ ≤ ε / 4 := by
    calc
      (n : ℝ) * δ ≤ (n + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 4 := by dsimp [δ]; field_simp
  have hWε : (W : ℝ) * ε' ≤ ε / 4 := by
    calc
      (W : ℝ) * ε' ≤ (W + 1) * ε' := mul_le_mul_of_nonneg_right (by linarith) hε'.le
      _ = ε / 4 := by dsimp [ε']; field_simp
  have hcoef : B + n * δ + ε / 4 ≤ (∑ i ∈ Finset.range W, Γ i) / 2 + ε := by
    dsimp [B, A]
    linarith
  filter_upwards [eventually_chain_le_exp C A (ε / 4) N hC (by positivity),
    eventually_interpolation_cost n a b δ B (ε / 4) ha hb (by positivity),
    eventually_ge_atTop N] with j hjchain hjcost hjN
  intro d hd
  obtain ⟨p, hp, he⟩ := hpoly j
  have hr : 0 < Real.exp (-δ * j) := Real.exp_pos _
  have hr1 : Real.exp (-δ * j) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg j)
  have heasy : ∀ φ ∈ Icc θ (θ + ℓ), ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ * j) →
      ‖MvPolynomial.eval ![Complex.exp (φ * Complex.I), k, d] p‖ ≤
        (2 : ℝ) ^ (n * j) * Real.exp (B * (j : ℝ) ^ 2) := by
    intro φ hφ k hk
    have hφL : φ ∈ Icc θ (θ + L) := ⟨hφ.1, hφ.2.trans (by linarith)⟩
    apply distance_bound p (n * j) (hp 2) (Complex.exp (φ * Complex.I)) k d
      (Real.exp (-ρ * j)) (Real.exp (B * (j : ℝ) ^ 2)) ?_ ?_ hd
    · rw [he, hE]
      exact (hchain j hjN φ hφL k hk).trans hjchain
    · intro z hz
      rw [he]
      exact (hN j hjN φ hφL k hk).2 z hz
  have hh := parameter_bound p (n * j) hp θ ℓ (Real.exp (-δ * j))
    ((2 : ℝ) ^ (n * j) * Real.exp (B * (j : ℝ) ^ 2)) hℓ hℓπ hr hr1
    (by positivity) d t₀ k₀ heasy
  rw [he] at hh
  apply (hh.trans hjcost).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

end CatalanCore.Uniform.Decay.Machine.RH.Hard
