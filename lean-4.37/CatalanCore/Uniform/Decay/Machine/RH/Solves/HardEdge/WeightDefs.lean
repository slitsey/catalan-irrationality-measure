module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

/-- The inverse-root row weight after removing the hard-edge root and Joukowski power. -/
noncomputable def rowCoefficient (p : Beta.Tuple) (H R : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(Real.pi * Complex.I) * (1 - 1 / z) ^ p.h * z ^ (-p.C) * H z / (8 * R z)


end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

