module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Horner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Rate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
open SolveAux Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.CurveSign

def literalCheck {n m : ℕ} (mass rate loss : ℚ) (expression : Expr n (m+1))
    (classification : List (Guard n (m+1))) (lo hi : Fin n→ℚ)
    (values : Fin m→RatInterval) (pi : RatInterval) : Bool :=
  let V := valuesWithPi values (piInverse pi)
  pi.strictPositive && checkAll classification lo hi V &&
    Relation.nonnegative.check (enclosure (normalize (.add expression (.neg (.const (mass*loss+rate))))) lo hi V)
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode
open SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

def hornerCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (c : EndpointCode D leaves J) (rate loss : ℚ) (lo hi : Fin n→ℚ)
    (values : Fin leaves.length→RatInterval) (pi : RatInterval) : Bool :=
  Direct.RateNormal.Horner.literalCheck D.blocks.totalMass rate loss c.expression c.classificationGuards lo hi values pi
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode
