module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
public import Mathlib.Topology.MetricSpace.Lipschitz
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set Filter
open CatalanCore.Uniform.Decay.Class

/-- Polynomial clearance in scaled coordinates from the actual physical pole grids. -/
def FarCrossing (D : ClassDRationalDesign) (x₀ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ j : Fin D.poleCount, ∀ k : ℤ,
    (n : ℝ)⁻¹ ^ 3 ≤ |x₀ - ((k : ℝ) - ((D.pole j).offset : ℝ)) / n|

/-- The upper path and its reflection, using their genuine arc-length measures. -/
def reflectedContour (γ : ℝ → ℂ) : Contour :=
  [{ γ := γ, J := Ioi 0, bank := 0 },
   { γ := fun t => star (γ t), J := Ioi 0, bank := 0 }]

/-- A fixed upper path from the crossing to a vertical ray and its reflection.
Local Lipschitz parametrization admits every locally rectifiable geometric path
with such a parametrization. The cone gives a uniform nonzero geometric angle
at the real crossing. No polynomial, determinant or gas comparison is assumed. -/
def AllowedContour (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour) : Prop :=
  pt 0 < 0 ∧
  FarCrossing D (pt 0) ∧
  ∃ γ : ℝ → ℂ,
    LocallyLipschitzOn (Ici 0) γ ∧
    γ 0 = (pt 0 : ℂ) ∧
    (∀ t > (0 : ℝ), 0 < (γ t).im) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0 : ℝ), |(γ t).re - pt 0| ≤ B * |(γ t).im|) ∧
    (∃ T : ℝ, 0 < T ∧ ∃ b : ℂ, 0 < b.im ∧
      ∀ t ≥ T, γ t = b + ((t - T : ℝ) : ℂ) * Complex.I) ∧
    Γ = reflectedContour γ

end CatalanCore.Uniform.Decay.Machine.Lowner

