module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set CatalanMeasure.Parametric Polynomial

noncomputable def height₀ {P : Parameters} (C : Curve P) (z : ℂ) : ℝ :=
  P.n0 * (-(C.g 3 z).re + ((C.g 0 z).re - P.g0/P.n0*Real.log ‖Beta.z₂ z‖)) +
    (P.h0+P.q0)*Real.log ‖1-z‖ - (P.n0+P.q0+P.g0+P.h0)*Real.log ‖z‖

noncomputable def height₁ {P : Parameters} (C : Curve P) (z : ℂ) : ℝ :=
  P.n0 * (-(C.g 3 z).re + ((C.g 1 z).re + P.g0/P.n0*Real.log ‖Beta.z₂ z‖)) +
    (P.h0+P.q0)*Real.log ‖1-z‖ - (P.n0+P.q0+P.g0+P.h0)*Real.log ‖z‖

theorem height_eq_max {P : Parameters} (C : Curve P) (z : ℂ) :
    C.height z = max (height₀ C z) (height₁ C z) := by
  let A := (C.g 0 z).re - P.g0/P.n0*Real.log ‖Beta.z₂ z‖
  let B := (C.g 1 z).re + P.g0/P.n0*Real.log ‖Beta.z₂ z‖
  have hn : (0:ℝ) ≤ P.n0 := Nat.cast_nonneg _
  change (P.n0:ℝ)*(-(C.g 3 z).re+max A B) +
    (P.h0+P.q0)*Real.log ‖1-z‖ - (P.n0+P.q0+P.g0+P.h0)*Real.log ‖z‖ = _
  by_cases h : A ≤ B
  · have hh : height₀ C z ≤ height₁ C z := by
      have hm := mul_le_mul_of_nonneg_left h hn
      dsimp [height₀,height₁,A,B] at *
      linarith
    rw [max_eq_right h,max_eq_right hh]
    rfl
  · have hh : height₁ C z ≤ height₀ C z := by
      have hm := mul_le_mul_of_nonneg_left (le_of_not_ge h) hn
      dsimp [height₀,height₁,A,B] at *
      linarith
    rw [max_eq_left (le_of_not_ge h),max_eq_left hh]
    rfl

/-- Two whole-path polynomial majorants prove the required strict height bound. -/
theorem reaches_of_polynomial_certificates {P : Parameters} (C : Curve P) {ρ : ℝ}
    (τ : ℝ → ℂ) (hτ : Continuous τ)
    (h0 : (τ 0).im = 0 ∧ 0 < (τ 0).re ∧ (τ 0).re < 1)
    (h1 : (τ 1).im = 0 ∧ -1 < (τ 1).re ∧ (τ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (τ s).im)
    (a M e₀ e₁ : ℝ) (p₀ p₁ : ℝ[X])
    (hM : M < ρ)
    (herr₀ : ∀ s ∈ Icc (0:ℝ) 1, height₀ C (τ s) - M - p₀.eval s ≤ e₀*(s-a)^2)
    (herr₁ : ∀ s ∈ Icc (0:ℝ) 1, height₁ C (τ s) - M - p₁.eval s ≤ e₁)
    (hcert₀ : ∀ s ∈ Icc (0:ℝ) 1, p₀.eval s+e₀*(s-a)^2 ≤ 0)
    (hcert₁ : ∀ s ∈ Icc (0:ℝ) 1, p₁.eval s+e₁ ≤ 0) : C.Reaches ρ := by
  refine ⟨τ,hτ,h0,h1,hi,?_⟩
  intro s hs
  rw [height_eq_max,max_lt_iff]
  constructor
  · linarith [herr₀ s hs,hcert₀ s hs]
  · linarith [herr₁ s hs,hcert₁ s hs]

#print axioms height_eq_max
#print axioms reaches_of_polynomial_certificates
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
