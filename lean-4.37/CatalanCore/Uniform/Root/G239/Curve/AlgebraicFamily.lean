module

public import CatalanCore.Uniform.Root.G239.Curve.NodeResidual
public import CatalanCore.Uniform.Root.G239.Curve.NodeJacobian

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem node_continuous_family :
    ∃ f : Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ) → (Fin 9 → ℝ),
      Continuous f ∧ ∀ t, f t∈nodeIntegerCertificate.carrier ∧
        ∀ x, x∈nodeIntegerCertificate.carrier → (nodeAlgebraicValue t.val x=0 ↔ x=f t) := by
  apply continuous_family_of_function_defectCheck nodeIntegerCertificate nodeIntegerDefect
    nodeCertificate_checked nodeAlgebraicValue nodeAlgebraicDerivative nodeParameterLo nodeParameterHi
    nodeAlgebraicValue_continuous
  · intro t ht x hx
    exact (nodeAlgebraic_hasFDerivAt t x).hasFDerivWithinAt
  · exact nodeResidual_contains
  · intro t ht x hx i j
    exact nodeJacobian_contains t x ht hx i j

#print axioms node_continuous_family

end CatalanCore.Uniform.Root.G239.Curve
