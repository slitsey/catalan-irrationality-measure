module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.HigherGeometry
public import CatalanCore.Uniform.Root.ClassDRow18Measure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
theorem row18_measure_of_curve (P : SolvingCurve row18Design 3.683006 7.34852) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(149.965 : ℝ)) < |((riemannZeta 3).re + Real.pi^2/6) - (p : ℝ)/q| := by
  exact classDRow18_measure P.positiveDecay



#print axioms row18_measure_of_curve
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
