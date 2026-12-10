module
public import CatalanCore.Uniform.Root.G239.Curve.NodeCoreChecks
public import CatalanCore.Uniform.Root.G239.Curve.RealNodeQuadratic
public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 200000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData
theorem nodeCore_physical (z : Fin 10 → ℝ) :
    ListPolynomial.value nodeCoreSource (List.ofFn z)=
      (nodeCoreDenominator : ℝ)*(dataOfCoordinates z).realNodeCore := by
  norm_num [ListPolynomial.value,ListPolynomial.monomial,nodeCoreSource,nodeCoreDenominator,
    List.ofFn_succ,realNodeCore,dataOfCoordinates,N2Real,A0,A1,A3,
    a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
#print axioms nodeCore_physical
end CatalanCore.Uniform.Root.G239.Curve
