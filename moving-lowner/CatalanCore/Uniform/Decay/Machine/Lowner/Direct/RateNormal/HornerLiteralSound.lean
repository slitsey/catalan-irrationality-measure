module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.HornerEndpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
open SolveAux Lowner Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- Literal metadata transport followed by the unchanged physical RateCheck
conclusion. No certificate for the looser original interval computation is used. -/
theorem endpoint_rate_of_literals {n : ℕ} {D : ClassDRationalDesign}
    {leaves : List (ValueLeaf n)} {J : Scalar n} (c : EndpointCode D leaves J)
    (N : Numbers D) (x : Fin n→ℝ) (hf : c.Fits N x)
    (mass rate rho loss : ℚ) (hmass : D.blocks.totalMass=mass)
    (expression : Expr n (leaves.length+1)) (hexpression : c.expression=expression)
    (classification : List (Guard n (leaves.length+1))) (hclassification : c.classificationGuards=classification)
    (hRho : N.rho≤(rho:ℝ)) (hDelta : N.delta=(loss:ℝ))
    (lo hi : Fin n→ℚ) (hx : InBox lo hi x) (values : Fin leaves.length→RatInterval)
    (hv : ∀j,(values j).Contains (actualValues leaves N.toNumbersAlgebra x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi)
    (hc : literalCheck mass rate loss expression classification lo hi values pi=true) :
    Banded.Root.RateCheck N (rate:ℝ) (rho:ℝ) :=
  c.hornerCheck_sound N x hf rate rho loss hRho hDelta lo hi hx values hv pi hp
    (endpoint_check_of_literals c mass rate loss expression classification lo hi values pi hmass hexpression hclassification hc)

#print axioms endpoint_rate_of_literals
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
