module

public import CatalanCore.Uniform.Root.G239.Curve.Rate

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem g239_curve_from_quartic :
    ∃ C : CatalanCore.Uniform.Decay.Machine.RH.Curve CatalanCore.GNV.g239,
      6519.75127*(4 : ℝ)^2≤C.rate ∧ C.Reaches (265.483*(4 : ℝ)) := by
  exact ⟨selectedCurve,selectedCurve_rate,selectedCurve_reaches⟩

end CatalanCore.Uniform.Root.G239.Curve
