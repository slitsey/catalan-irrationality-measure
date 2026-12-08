module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

/-- Positive radical associated with the two nonreal branch points. -/
noncomputable def R (ξ η t : ℝ) : ℝ := Real.sqrt ((t-ξ)^2+η^2)

/-- Positive real uniformizing coordinate when η>0. -/
noncomputable def w (ξ η t : ℝ) : ℝ := (t-ξ+R ξ η t)/η

/-- Real logarithmic charge potential. Its product by t-x has value zero at x. -/
noncomputable def ell (ξ η x t : ℝ) : ℝ :=
  Real.log |(w ξ η t-w ξ η x)/(w ξ η t+1/w ξ η x)|

noncomputable def term (ξ η x t : ℝ) : ℝ := (t-x)*ell ξ η x t

/-- The additive normalization, for any finite signed charge list. -/
noncomputable def L (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℝ :=
  (charges.map fun c => c.2*c.1*Real.log (w ξ η c.1)).sum

noncomputable def U (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  L ξ η charges + (charges.map fun c => c.2*term ξ η c.1 t).sum

noncomputable def radicalMoment (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℝ :=
  (charges.map fun c => c.2*R ξ η c.1).sum

noncomputable def logarithmicMoment (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℝ :=
  (charges.map fun c => c.2*Real.log (w ξ η c.1)).sum

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
