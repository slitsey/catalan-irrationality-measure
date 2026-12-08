module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Constructors
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteShortFactors
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Factory
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner Lowner.Numbers.Box

def cacheCheck (cache : KernelCache) (g : GeometryFormat)
    (lo hi : Fin g.unknownCount → ℚ) : Bool := cache.check g lo hi

def finitePathPayload (bits : ℕ) (g : GeometryFormat) (q : Scalar g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) (a h : ℚ) : CoefficientData×ℚ :=
  (finiteDiskInput g q lo hi).affineFactor bits a h (rationalDisk 0)

def finiteKFactors (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (q : Scalar g.unknownCount) (j : ℕ) (c : ℚ)
    (lo hi : Fin g.unknownCount → ℚ) (a h : ℚ) : List (CoefficientData×ℚ) :=
  let A := packedArithmetic bits
  let p := finiteInput bits g q lo hi
  let exponent := 3+4*j-(4*(if FiniteFactory.atPole g q then 1 else 0)+2*(if FiniteFactory.atRoot g q then 1 else 0))
  let otherFactors := (p.momentFactors A 2 j exponent (A.rational c) (A.time a h) Ball.zero).dropLast
  ballFactorPayloads otherFactors ++ [composePayload cache (finitePathPayload bits g q lo hi a h)]

def infinityKernelPayload (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (lo hi : Fin g.unknownCount → ℚ) (a h : ℚ) : CoefficientData×ℚ :=
  let A := packedArithmetic bits
  let p := infinityInput bits g lo hi
  let t := A.time a h
  homogeneousPayload cache (ballFactorPayload (p.numTime A 2 t))
    (ballFactorPayload (InfinityInput.denTime A 2 t))

def infinityKFactors (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (lo hi : Fin g.unknownCount → ℚ) (a h : ℚ) (level : Bool) : List (CoefficientData×ℚ) :=
  let A := packedArithmetic bits
  let p := infinityInput bits g lo hi
  let t := A.time a h
  let om := A.oneMinus t
  ballFactorPayloads [A.rational 2,A.rational 3] ++ [infinityKernelPayload bits cache g lo hi a h] ++
    ballFactorPayloads (if level then [p.numTime A 2 t,om] else
      [om,om,om,A.add (A.rational 1) (A.mul (A.rational 2) t)])

def factors (bits : ℕ) (cache : KernelCache) (g : GeometryFormat) (leaf : ValueLeaf g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) (pc : PieceCertificate) : RowFactorTriple :=
  match leaf with
  | .reW q | .imW q =>
    (finiteKFactors bits cache g q 1 1 lo hi pc.a pc.h,finiteShortSDFactors bits g q lo hi pc.a pc.h)
  | .V q =>
    (finiteKFactors bits cache g q 2 (1/2) lo hi pc.a pc.h,finiteShortSDFactors bits g q lo hi pc.a pc.h)
  | .rePhaseInf | .imPhaseInf =>
    (infinityKFactors bits cache g lo hi pc.a pc.h false,(infinityFactors bits g lo hi pc.a pc.h false).2)
  | .L =>
    (infinityKFactors bits cache g lo hi pc.a pc.h true,(infinityFactors bits g lo hi pc.a pc.h true).2)

end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
