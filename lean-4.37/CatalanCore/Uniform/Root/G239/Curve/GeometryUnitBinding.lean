module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryUnitChecks
public import CatalanCore.Uniform.Root.G239.Curve.RealQuartic
public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData
theorem geometryUnit_physical (v : Fin 4 → ℝ) :
    ListPolynomial.value geometryUnitSource (List.ofFn v)=
      (geometryUnitDenominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant
        (-6291461/1048577 : ℝ) := by
  norm_num [ListPolynomial.value,ListPolynomial.monomial,geometryUnitSource,
    geometryUnitDenominator,List.ofFn_succ,coefficientData,monicDiscriminant,
    monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,quarticDiscriminant,
    A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
#print axioms geometryUnit_physical
end CatalanCore.Uniform.Root.G239.Curve
