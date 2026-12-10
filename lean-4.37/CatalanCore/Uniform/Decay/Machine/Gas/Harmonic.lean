module

public import CatalanCore.Uniform.Decay.Machine.Contour
public import CatalanCore.Uniform.Decay.Machine.Gas.Harmonic.Contour
public import CatalanCore.Uniform.Decay.Machine.Gas.Harmonic.Weyl
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

set_option linter.style.longLine false

/-! # A weakly harmonic function with a limit at infinity is constant; finite sets are null for a contour -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology
open scoped Laplacian ContDiff

/-- A weakly harmonic function on the plane with limit `ℓ` at infinity equals `ℓ` wherever it is continuous. -/
theorem eq_of_weaklyHarmonic {g : ℂ → ℝ} {ℓ : ℝ} (hg : LocallyIntegrable g)
    (h : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ z, g z * Δ ψ z = 0)
    (hlim : Tendsto g (cocompact ℂ) (𝓝 ℓ)) {z : ℂ} (hz : ContinuousAt g z) : g z = ℓ := by
  exact HarmonicAux.weak_harmonic_constant hg h hlim hz

/-- A finite set of points is null for a contour. -/
theorem Contour.measure_finite (Γ : Contour) (F : Finset ℂ) : Γ.measure {s | s.1 ∈ F} = 0 := by
  exact HarmonicAux.contour_finite_null Γ F

#print axioms eq_of_weaklyHarmonic
#print axioms Contour.measure_finite

end CatalanCore.Uniform.Decay.Machine
