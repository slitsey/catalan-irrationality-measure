module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.HigherGeometry
public import CatalanCore.Uniform.Root.ClassDRow19Measure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD


theorem row19_measure_of_curve (P : SolvingCurve row19Design 3.658698 7.38254) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(53.661 : ℝ)) < |((riemannZeta 3).re - Real.pi^4/30) - (p : ℝ)/q| := by
  exact classDRow19_measure P.positiveDecay

#print axioms row19_measure_of_curve
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
