module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeSource

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem inverse_nonzero_of_defect (bases : Powers) {P : Parameters} (d : AlgebraicData P)
    (U J : ℝ → ℂ) (s : ℝ)
    (h : ‖(timePhysicalQuantities bases d U J).inverseDefect s‖ ≤ 1/1000) : J s ≠ 0 := by
  intro hz
  have he : (timePhysicalQuantities bases d U J).inverseDefect s = 1 := by
    simp only [timePhysicalQuantities,programRootQuantities,timeOperations,hz,zero_mul,neg_zero,add_zero]
    norm_num [Operations.integer,timeOperations,Powers.value,GaussianInt.toComplex_def']
  rw [he] at h
  norm_num at h

#print axioms inverse_nonzero_of_defect
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
