module

public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalDiscriminantDegree

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 20000

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

theorem deltaPolynomial_zero {P : Parameters} (d : AlgebraicData P) :
    d.deltaPolynomial.eval 0=0 := by
  rw [deltaPolynomial_eval]
  norm_num [reducedDiscriminant,N2,N3,N4,A0,B0]
  <;> ring

theorem deltaPolynomial_derivative_zero {P : Parameters} (d : AlgebraicData P) :
    d.deltaPolynomial.derivative.eval 0=0 := by
  simp [deltaPolynomial,reducedDiscriminant,N2Polynomial,N3Polynomial,N4Polynomial,
    Polynomial.derivative_mul,Polynomial.derivative_pow,A0,A1,B0,B1,C0]
  <;> ring

theorem deltaPolynomial_one {P : Parameters} (d : AlgebraicData P) :
    d.deltaPolynomial.eval 1=0 := by
  rw [deltaPolynomial_eval]
  norm_num [reducedDiscriminant,N2,N3,N4,A0,A1,A3,B0,B1,B4]
  <;> ring

theorem deltaPolynomial_degree {P : Parameters} (d : AlgebraicData P) (hn : 0<P.n0) :
    d.deltaPolynomial.natDegree≤15 := deltaPolynomial_degree_structural d hn

#print axioms deltaPolynomial_zero
#print axioms deltaPolynomial_derivative_zero
#print axioms deltaPolynomial_one
#print axioms deltaPolynomial_degree

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
