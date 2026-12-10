module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Evaluation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Clearing the denominator in a quartic substitution; the source coefficients remain opaque. -/
def chartClearedQuartic (c : Fin 5 → ℂ) (R D B : ℂ) : List ℂ :=
  [c 0*D^4+c 1*R*D^3+c 2*R^2*D^2+c 3*R^3*D+c 4*R^4,
   B*(c 1*D^3+2*c 2*R*D^2+3*c 3*R^2*D+4*c 4*R^3),
   B^2*(c 2*D^2+3*c 3*R*D+6*c 4*R^2),
   B^3*(c 3*D+4*c 4*R),B^4*c 4]

theorem chart_cleared_quartic_eval (bases : Powers) (x u R D B : ℂ) (hD : D ≠ 0)
    (c : Fin 5 → ℂ) :
    Program.horner (scalarOperations bases x) u (chartClearedQuartic c R D B)=
      D^4*Program.horner (scalarOperations bases x) ((R+B*u)/D) [c 0,c 1,c 2,c 3,c 4] := by
  simp only [chartClearedQuartic,Program.horner,scalar_integer]
  simp only [scalarOperations]
  field_simp [hD]
  ring

#print axioms chart_cleared_quartic_eval
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source