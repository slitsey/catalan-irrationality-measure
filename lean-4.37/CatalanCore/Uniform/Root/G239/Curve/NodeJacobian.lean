module

public import CatalanCore.Uniform.Root.G239.Curve.NodeDomain
public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.IntegerColumns

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeJacobian_contains (t : ℝ) (x : Fin 9 → ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ))
    (hx : x∈nodeIntegerCertificate.carrier) (i j : Fin 9) :
    (nodeIntegerCertificate.jacobian i j).Contains
      (nodeAlgebraicDerivative t x (Pi.single j 1) i) := by
  have hJac := nodeListKrawczyk_checked.2.2.2.2.2.2.2.2.1
  let index : Fin 99 := ⟨9+10*i.val+(j.val+1),by omega⟩
  have h := nodeRow_wholeBox t x ht hx index
  rw [nodeAlgebraicDerivative_raw]
  change (IntegerSystem.liftBounds ((nodeListJacobianColumns[j.val]!)[i.val]!) nodeListScale).Contains _
  rw [← hJac,IntegerSystem.jacobianColumns_entry]
  exact h

#print axioms nodeJacobian_contains

end CatalanCore.Uniform.Root.G239.Curve
