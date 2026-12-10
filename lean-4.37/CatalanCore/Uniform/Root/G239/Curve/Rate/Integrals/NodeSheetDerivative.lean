module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodeSheetQuotient

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

theorem nodePath_comp_hasDerivAt (f : ℂ → ℂ) (a b : ℝ) (w f' : ℂ)
    (hf : HasDerivAt f f' w) :
    HasDerivAt (fun s => f (nodePath a b w s)) (((b-a : ℝ) : ℂ)*f') (1/2) := by
  have hf' : HasDerivAt f f' (nodePath a b w (1/2)) := by simpa only [nodePath_half] using hf
  have hh := (hf'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1/2)
    (nodePath_hasDerivAt a b w (1/2))
  convert hh using 1 <;> first | rfl | simp [nodePathDerivative,mul_comm]

theorem nodeSheetQuotient_half_derivative (f : ℂ → ℂ) (a b : ℝ) (w f' : ℂ)
    (hf : HasDerivAt f f' w) :
    nodeSheetQuotient f a b w (1/2)=(((b-a : ℝ) : ℂ)*f') :=
  nodeSheetQuotient_half f a b w _ (nodePath_comp_hasDerivAt f a b w f' hf)

#print axioms nodePath_comp_hasDerivAt
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
