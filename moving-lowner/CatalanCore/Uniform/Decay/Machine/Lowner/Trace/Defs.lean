module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Geometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

/-- The three scalar normalizations of the logarithmic charge representation. -/
structure Moments (ξ η : ℝ) (charges : List (ℝ × ℝ)) : Prop where
  weight : (charges.map Prod.snd).sum = -2
  radical : Primitive.radicalMoment ξ η charges = 0
  logarithmic : Primitive.logarithmicMoment ξ η charges = 0

noncomputable def ratio (ξ η x : ℝ) (w : ℂ) : ℂ :=
  (w - (Primitive.w ξ η x : ℂ)) / (w + (Primitive.w ξ η x : ℂ)⁻¹)

/-- Principal logarithms of the positive-imaginary Mobius ratios on the cover. -/
noncomputable def phase (ξ η : ℝ) (charges : List (ℝ × ℝ)) (w : ℂ) : ℂ :=
  (Real.pi : ℂ) * I +
    (charges.map fun q => (q.2 : ℂ) * Complex.log (ratio ξ η q.1 w)).sum

noncomputable def firstMoment (charges : List (ℝ × ℝ)) : ℝ :=
  (charges.map fun q => q.2 * q.1).sum

/-- The unique constant making the logarithmic primitive zero at the tip. -/
noncomputable def constant (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℂ :=
  (Primitive.L ξ η charges : ℂ) + (Real.pi : ℂ) * I / 2 * (firstMoment charges : ℂ)

/-- Explicit marked potential; charge singularities have continuous primitives. -/
noncomputable def potential (ξ η : ℝ) (charges : List (ℝ × ℝ)) (w : ℂ) : ℂ :=
  (Real.pi : ℂ) * I * CoverAux.projection ξ η w +
    (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η w - (q.1 : ℂ)) *
      Complex.log (ratio ξ η q.1 w)).sum + constant ξ η charges

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

