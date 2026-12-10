module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Bounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Exponential

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace Solves

/-- The physical coefficient estimates, before absorbing their fixed constant. -/
def StepEstimates (P : Parameters) (C : Curve P) (δ θ L : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
    ‖k‖ ≤ Real.exp (-δ * j) → ∀ i, i < (Beta.word P).length →
      let p := Beta.tuple P j i
      let m := ((Beta.word P)[i]?).getD Beta.Move.n
      p.Adm ∧ (m.step p).Adm ∧ m.step p = Beta.tuple P j (i + 1) ∧
      Beta.D p (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
      ∃ Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ,
        Beta.IsSol p (Complex.exp (φ * Complex.I)) k Y ∧
        ∀ c : ℂ, Tendsto (Beta.Move.value p Y m) m.place (𝓝 c) →
          Beta.Move.factor p m * ‖c‖ ≤
            A * Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε) * j)

/-- The separable kernel estimate keeps the two factors at the same point of the loop. -/
def KernelEstimates (P : Parameters) (δ θ L ρ : ℝ) : Prop :=
  ∃ A r : ℝ, r < ρ ∧ ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
    ‖k‖ ≤ Real.exp (-δ * j) →
      Beta.D (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
      ∃ (γ : ℝ → ℂ) (Λ : NNReal) (α β : ℂ → ℝ),
        LipschitzWith Λ γ ∧
        ((γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1) ∧
        ((γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im) ∧
        (∀ z, 0 < β z) ∧ ContinuousOn β (Beta.loop γ) ∧
        (∀ ξ ∈ Beta.loop γ, ∀ η ∈ Beta.loop γ,
          ‖Beta.kernel (Beta.nominal P j) (Complex.exp (φ * Complex.I)) k ξ η‖ ≤ α ξ * β η) ∧
        ∀ ξ ∈ Beta.loop γ,
          (2 * Λ) * (α ξ * β ξ * ‖Beta.density (Beta.nominal P j) ξ‖) ≤ A * Real.exp (r * j)

/-- These are the two estimates to be obtained from the exact local frames. -/
structure Estimates (P : Parameters) (C : Curve P) (δ θ L : ℝ) : Prop where
  steps : StepEstimates P C δ θ L
  kernel : ∀ ρ, C.Reaches ρ → KernelEstimates P δ θ L ρ

/-- Algebraic assembly once the local-frame estimates have been supplied. -/
theorem Estimates.solves {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L ρ : ℝ} (hρ : C.Reaches ρ) (h : Estimates P C δ θ L) :
    ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) →
      (∀ i < (Beta.word P).length, Beta.D (Beta.tuple P j i) (Complex.exp (φ * Complex.I)) k ≠ 0 ∧
        ‖Beta.D (Beta.tuple P j (i + 1)) (Complex.exp (φ * Complex.I)) k‖ ≤
          Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε) * j) *
            ‖Beta.D (Beta.tuple P j i) (Complex.exp (φ * Complex.I)) k‖) ∧
      ∀ d : ℂ, ‖d‖ ≤ Real.exp (-ρ * j) → Beta.E P j (Complex.exp (φ * Complex.I)) k d ≠ 0 := by
  intro ε hε
  obtain ⟨A, hA⟩ := h.steps (ε / 2) (half_pos hε)
  obtain ⟨B, r, hr, hB⟩ := h.kernel ρ hρ
  have habsorb : ∀ᶠ j : ℕ in atTop, ∀ i, i < (Beta.word P).length →
      A * Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε / 2) * j) ≤
        Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε) * j) := by
    have he := eventually_const_mul_exp_le A 0 (ε / 2) (half_pos hε)
    filter_upwards [he] with j hj
    intro i _
    have hle : A ≤ Real.exp ((ε / 2) * j) := by simpa using hj
    calc
      _ ≤ Real.exp ((ε / 2) * j) *
          Real.exp ((((Beta.word P)[i]?.map fun m => P.n0 * C.exponent m).getD 0 + ε / 2) * j) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  filter_upwards [hA, hB, habsorb, eventually_exp_contraction B r ρ hr,
      eventually_gt_atTop (0 : ℕ)] with j hjA hjB hjabs hjcontract hjpos
  intro φ hφ k hk
  constructor
  · intro i hi
    obtain ⟨hp, hm, hnext, hD, Y, hY, hc⟩ := hjA φ hφ k hk i hi
    refine ⟨hD, ?_⟩
    have hs := step_bound_of_coefficient hp _ hm hY hD _ hc
    rw [hnext] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (hjabs i hi) (norm_nonneg _))
  · obtain ⟨hD, γ, Λ, α, β, hγ, h0, h1, hi, hβ, hβc, hK, hdiag⟩ := hjB φ hφ k hk
    apply disc_of_kernel_bound hP hjpos hD γ Λ hγ h0 h1 hi α β hβ hβc hK ρ
    refine ⟨B * Real.exp ((r - ρ) * j), hjcontract, ?_⟩
    intro ξ hξ
    calc
      Real.exp (-ρ * j) * (2 * Λ) * (α ξ * β ξ * ‖Beta.density (Beta.nominal P j) ξ‖) =
          Real.exp (-ρ * j) * ((2 * Λ) * (α ξ * β ξ * ‖Beta.density (Beta.nominal P j) ξ‖)) := by ring
      _ ≤ Real.exp (-ρ * j) * (B * Real.exp (r * j)) :=
        mul_le_mul_of_nonneg_left (hdiag ξ hξ) (Real.exp_pos _).le
      _ = B * Real.exp ((r - ρ) * j) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 1
        congr 1
        ring

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

