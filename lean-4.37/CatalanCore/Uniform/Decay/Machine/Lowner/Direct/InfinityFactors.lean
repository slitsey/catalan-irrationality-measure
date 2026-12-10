module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityFactorySound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux

/-- Only the short constituent factors are formed here. The residual runtime
multiplies their literal readouts once with raw packed integers. -/
def infinityBallFactors (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) (level : Bool) : List Ball×List Ball×List Ball :=
  let A := packedArithmetic bits
  let p := infinityInput bits geometry lo hi
  let t := A.time a h
  let kernel := p.kernelBall A geometry (A.parameters lo hi) 2 t
  let om := A.oneMinus t
  let numerator := if level then
    [A.rational 2,A.rational 3,kernel,p.numTime A 2 t,om] else
    [A.rational 2,A.rational 3,kernel,om,om,om,A.add (A.rational 1) (A.mul (A.rational 2) t)]
  (numerator,(A.rational 2)::p.poles.map (p.factor A 2 t),
    [p.amplitude,A.betaTip t 2,p.factor A 2 t (p.lower A)]++p.roots.map (p.factor A 2 t))

/-- C63 payload in the agreed K,D,S order. Every coefficient list is short;
no expanded K*v or residual polynomial is stored in a row's data. -/
def infinityFactors (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) (level : Bool) :
    List (CoefficientData×ℚ)×List (CoefficientData×ℚ)×List (CoefficientData×ℚ) :=
  let ps := infinityBallFactors bits geometry lo hi a h level
  (ballFactorPayloads ps.1,ballFactorPayloads ps.2.1,ballFactorPayloads ps.2.2)

end CatalanCore.Uniform.Decay.Machine.Direct
