module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.AllUnits
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.UnitModels

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

 theorem rateUnitAnchor_realizes (i : Fin 9) :
    Realizes unitBases 2048 (rateUnitAnchor i) (fun _ : ℂ => (ratePathAnchor i:ℂ)) := by
  fin_cases i
  · convert realizes_constant unitBases 2048 (-2,0) ⟨0,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (-2,0) ⟨0,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (1,0) ⟨1,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (1,0) ⟨1,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (1,0) ⟨1,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (0,0) ⟨0,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (0,0) ⟨0,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (1,0) ⟨0,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']
  · convert realizes_constant unitBases 2048 (1,0) ⟨0,0,0,0⟩ using 1 <;>
      norm_num [rateUnitAnchor,ratePathAnchor,unitBases,Powers.value,GaussianInt.toComplex_def']

 theorem rateUnitHeight_realizes :
    Realizes unitBases 2048 rateUnitHeight (fun _ : ℂ => (5/4:ℂ)) := by
  convert Continuation.chartHeight_realizes using 1 <;> norm_num [rateUnitHeight]

 theorem ratePathPower_pos (i : Fin 9) : 0<ratePathPower i := by
  fin_cases i <;> norm_num [ratePathPower]

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
