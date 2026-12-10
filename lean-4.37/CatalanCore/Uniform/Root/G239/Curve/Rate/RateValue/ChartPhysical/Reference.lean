module
public import CatalanCore.Uniform.Root.G239.Curve.Coefficients
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanMeasure.Parametric

noncomputable def chartModeReference (P : Parameters) (k : Fin 4) (z : ℂ) : ℂ :=
  if k=3 then -(AlgebraicData.b1 P : ℂ)/z-(AlgebraicData.b2 P : ℂ)/(z-1)-1/(z+Complex.I)
  else (if k=0 then -(AlgebraicData.a1 P : ℂ) else if k=1 then -(AlgebraicData.beta P : ℂ) else 0)/(z+Complex.I)

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source