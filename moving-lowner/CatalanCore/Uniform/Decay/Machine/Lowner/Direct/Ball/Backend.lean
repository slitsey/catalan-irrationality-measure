module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PackedV
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueCheck
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.CurveSign

def packCoefficients (base : ℤ) : List (ℤ×ℤ) → ℤ×ℤ
  | [] => (0,0)
  | c::cs => let rest := packCoefficients base cs; (c.1+base*rest.1,c.2+base*rest.2)

def packedFactor (p : CoefficientData×ℚ) : Kernel.Poly :=
  let cap := p.1.coefficients.foldl (fun acc c=>max acc (max c.1.natAbs c.2.natAbs)) 0
  let width := cap.log2+2
  let depth := if p.1.coefficients.length≤1 then 0 else (p.1.coefficients.length-1).log2+1
  let z := packCoefficients (2^width) p.1.coefficients
  let off := Kernel.offset width depth
  ⟨width,depth,p.1.bits,p.1.pole,p.1.coefficients.length,
    ((z.1+(off:ℤ)).toNat,(z.2+(off:ℤ)).toNat),p.2⟩

def negativeFactor : Kernel.Poly := packedFactor (⟨0,0,[(-1,0)]⟩,0)

def rootScore (argument guess : ℚ×ℚ) : ℚ :=
  let square := Kernel.qmul guess guess
  Kernel.qsize (argument.1-square.1,argument.2-square.2)/guess.1

def chooseRoot (argument : Kernel.Poly) (guesses : List RootGuess) : ℚ×ℚ :=
  let centre := argument.point
  guesses.foldl (fun best g=>
    if 0<g.centre.1 ∧ rootScore centre g.centre<rootScore centre best then g.centre else best) (1,0)

def pieceTarget (p : PieceCertificate) (negate : Bool) : ℚ×ℚ :=
  if negate then (-p.target.2,-p.target.1) else p.target

def kernelPiece (p : PieceCertificate) (factors : RowFactorTriple)
    (imaginary negate : Bool) : Kernel.Piece :=
  let K := (if negate then [negativeFactor] else [])++factors.1.map packedFactor
  let D := factors.2.1.map packedFactor
  let S := factors.2.2.map packedFactor
  let v := p.v.kernel
  let res : List Kernel.Poly := v::v::D++D++S
  let total := (res.map Kernel.Poly.bits).sum
  let cap := Kernel.productNat (res.map Kernel.Poly.integerMass)+2^total
  let width := cap.log2+4
  let depth := ((res.map (fun q : Kernel.Poly=>q.count-1)).sum).log2+1
  let kv : List Kernel.Poly := v::K
  let kvWidth := (Kernel.productNat (kv.map Kernel.Poly.integerMass)).log2+4
  let kvDepth := ((kv.map (fun q : Kernel.Poly=>q.count-1)).sum).log2+1
  let precision := min 128 (kv.map Kernel.Poly.bits).sum
  ⟨p.a,p.h,p.delta,p.positive,imaginary,v,D,S,K,
    S.map (fun s=>chooseRoot s p.signPoint.rootGuesses),width,depth,kvWidth,kvDepth,
    precision,pieceTarget p negate⟩

/-- The single packed numeric parameter expected by Row.ValueCheck. The
frozen kernel checks its own principal-root disks; there is no external
point Boolean in the numeric path. -/
def packedNumericTest (certificate : IntegralCertificate)
    (factors : PieceCertificate → RowFactorTriple)
    (imaginary negate : Bool) (target : RatInterval) : Bool :=
  Kernel.checkIntegral (certificate.pieces.map (fun p=>kernelPiece p (factors p) imaginary negate))
    (target.lo,target.hi)

end CatalanCore.Uniform.Decay.Machine.Direct
