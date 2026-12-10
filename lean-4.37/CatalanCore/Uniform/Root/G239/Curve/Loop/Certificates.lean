module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Heights
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Integral

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set CatalanMeasure.Parametric Polynomial

/-- Derivative approximation and two polynomial sign certificates control both heights. -/
theorem reaches_of_derivative_certificates {P : Parameters} (C : Curve P) {ρ : ℝ}
    (τ : ℝ → ℂ) (hτ : Continuous τ)
    (h0 : (τ 0).im = 0 ∧ 0 < (τ 0).re ∧ (τ 0).re < 1)
    (h1 : (τ 1).im = 0 ∧ -1 < (τ 1).re ∧ (τ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (τ s).im)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (e₀ e₁ : ℝ) (he₁ : 0 ≤ e₁)
    (p₀ p₁ : ℝ[X]) (D₀ D₁ : ℝ → ℝ)
    (hc₀ : ContinuousOn (fun s => height₀ C (τ s)) (Icc (0:ℝ) 1))
    (hc₁ : ContinuousOn (fun s => height₁ C (τ s)) (Icc (0:ℝ) 1))
    (hD₀ : ContinuousOn D₀ (Icc (0:ℝ) 1)) (hD₁ : ContinuousOn D₁ (Icc (0:ℝ) 1))
    (hd₀ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => height₀ C (τ s)) (D₀ s) s)
    (hd₁ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => height₁ C (τ s)) (D₁ s) s)
    (hanchor₀ : p₀.eval a = 0)
    (hanchor₁ : height₁ C (τ a)-height₀ C (τ a) ≤ p₁.eval a)
    (herr₀ : ∀ s ∈ Icc (0:ℝ) 1, ‖D₀ s-p₀.derivative.eval s‖ ≤ 2*e₀*|s-a|)
    (herr₁ : ∀ s ∈ Icc (0:ℝ) 1, ‖D₁ s-p₁.derivative.eval s‖ ≤ e₁)
    (hnode : height₀ C (τ a) < ρ)
    (hcert₀ : ∀ s ∈ Icc (0:ℝ) 1, p₀.eval s+e₀*(s-a)^2 ≤ 0)
    (hcert₁ : ∀ s ∈ Icc (0:ℝ) 1, p₁.eval s+e₁ ≤ 0) : C.Reaches ρ := by
  let M := height₀ C (τ a)
  let F₀ : ℝ → ℝ := fun s => height₀ C (τ s)-M-p₀.eval s
  let F₁ : ℝ → ℝ := fun s => height₁ C (τ s)-M-p₁.eval s
  let d₀ : ℝ → ℝ := fun s => D₀ s-p₀.derivative.eval s
  let d₁ : ℝ → ℝ := fun s => D₁ s-p₁.derivative.eval s
  have hf₀ : ContinuousOn F₀ (Icc (0:ℝ) 1) :=
    (hc₀.sub continuousOn_const).sub p₀.continuous.continuousOn
  have hf₁ : ContinuousOn F₁ (Icc (0:ℝ) 1) :=
    (hc₁.sub continuousOn_const).sub p₁.continuous.continuousOn
  have hdd₀ : ContinuousOn d₀ (Icc (0:ℝ) 1) := hD₀.sub p₀.derivative.continuous.continuousOn
  have hdd₁ : ContinuousOn d₁ (Icc (0:ℝ) 1) := hD₁.sub p₁.derivative.continuous.continuousOn
  have hdf₀ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt F₀ (d₀ s) s :=
    fun s hs => ((hd₀ s hs).sub_const M).sub (p₀.hasDerivAt s)
  have hdf₁ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt F₁ (d₁ s) s :=
    fun s hs => ((hd₁ s hs).sub_const M).sub (p₁.hasDerivAt s)
  have hfa₀ : F₀ a = 0 := by dsimp [F₀,M]; rw [hanchor₀]; ring
  have hfa₁ : F₁ a ≤ 0 := by dsimp [F₁,M]; linarith [hanchor₁]
  apply reaches_of_polynomial_certificates C τ hτ h0 h1 hi a M e₀ e₁ p₀ p₁ hnode
  · intro s hs
    have hh := quadratic_primitive_error hf₀ hdd₀ hdf₀ ha herr₀ s hs
    rw [hfa₀,sub_zero] at hh
    have hh' : |F₀ s| ≤ e₀*(s-a)^2 := by
      have he : 2*e₀/2 = e₀ := by ring
      simpa only [Real.norm_eq_abs,he] using hh
    exact (le_abs_self (F₀ s)).trans hh'
  · intro s hs
    have hh := uniform_primitive_error hf₁ hdd₁ hdf₁ he₁ ha herr₁ s hs
    have hle : F₁ s-F₁ a ≤ e₁ := (le_abs_self _).trans hh
    change F₁ s ≤ e₁
    linarith
  · exact hcert₀
  · exact hcert₁

#print axioms reaches_of_derivative_certificates
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
