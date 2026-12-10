module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinData
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointRaw
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z3Data
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open PeriodSigns.Arithmetic.Unit

structure GaussianFraction where
  numerator : ℤ × ℤ
  denominator : ℕ

def GaussianFraction.add (p q : GaussianFraction) : GaussianFraction :=
  ⟨(p.numerator.1*q.denominator+q.numerator.1*p.denominator,
    p.numerator.2*q.denominator+q.numerator.2*p.denominator),p.denominator*q.denominator⟩
def GaussianFraction.neg (p : GaussianFraction) : GaussianFraction :=
  ⟨(-p.numerator.1,-p.numerator.2),p.denominator⟩
def GaussianFraction.sub (p q : GaussianFraction) := p.add q.neg
def GaussianFraction.mul (p q : GaussianFraction) : GaussianFraction :=
  ⟨(p.numerator.1*q.numerator.1-p.numerator.2*q.numerator.2,
    p.numerator.1*q.numerator.2+p.numerator.2*q.numerator.1),p.denominator*q.denominator⟩
def GaussianFraction.inv (p : GaussianFraction) : GaussianFraction :=
  ⟨(p.numerator.1*p.denominator,-p.numerator.2*p.denominator),
    p.numerator.1.natAbs^2+p.numerator.2.natAbs^2⟩
def GaussianFraction.div (p q : GaussianFraction) := p.mul q.inv

def constantFraction (p : Poly) : GaussianFraction := ⟨p.numerator,p.denominator.value unitBases⟩
def midpointRaw (p : Kernel.Poly) : ℤ × ℤ :=
  Kernel.rotate (Kernel.pointRaw p.width p.depth p.packed.1 p.packed.2) ((4-p.pole%4)%4)
def midpointFraction (p : Kernel.Poly) : GaussianFraction := ⟨midpointRaw p,2*unitScale⟩
def endpointFraction (p : Kernel.Poly) (start : Bool) : GaussianFraction := ⟨endpointRaw p start,2*unitScale⟩
def scalarOne : GaussianFraction := ⟨(1,0),1⟩
def scalarI : GaussianFraction := ⟨(0,1),1⟩
def scalarTwo : GaussianFraction := ⟨(2,0),1⟩
def scalarQuarter : GaussianFraction := ⟨(1,0),4⟩
def scalarSixteenth : GaussianFraction := ⟨(1,0),16⟩
def scalarZeroPoint : GaussianFraction := ⟨(0,5),4⟩
def scalarHalfPoint : GaussianFraction := ⟨(2,5),4⟩

def scalarMiddleCentres : GaussianFraction × GaussianFraction :=
  let a1 := constantFraction unitNormalized.a1
  let a2 := constantFraction unitNormalized.a2
  let a3 := constantFraction unitNormalized.a3
  let b1 := constantFraction unitNormalized.b1
  let b2 := constantFraction unitNormalized.b2
  let beta := (scalarOne.add b1).add b2
  let z0 := scalarZeroPoint
  let zh := scalarHalfPoint
  let zeroRef := ((b1.neg.div z0).sub (b2.div (z0.sub scalarOne))).sub
    (scalarOne.div (z0.add scalarI))
  let zeroCentre := zeroRef.add (scalarSixteenth.mul (midpointFraction RateIntegrals.Arithmetic.Z3.approximation))
  let h0 := (a1.neg.div (zh.add scalarI)).add
    (scalarQuarter.mul (midpointFraction RateIntegrals.Arithmetic.H0.approximation))
  let h1 := (beta.neg.div (zh.add scalarI)).add
    (scalarQuarter.mul (midpointFraction RateIntegrals.Arithmetic.H1.approximation))
  let h2 := scalarQuarter.mul (midpointFraction RateIntegrals.Arithmetic.H2.approximation)
  let total := ((a2.sub b2).div (zh.sub scalarOne)).sub
    (((scalarTwo.mul a3).add b1).div zh)
  (zeroCentre,((total.sub h0).sub h1).sub h2)

def scalarDifferences : GaussianFraction × GaussianFraction :=
  let centres := scalarMiddleCentres
  ((endpointFraction joinApproximation true).sub centres.1,
   (endpointFraction joinApproximation false).sub centres.2)

def scalarMiddleCheck : Bool :=
  let differences := scalarDifferences
  decide (0<differences.1.denominator ∧ 0<differences.2.denominator ∧
    1000000*pairL1 differences.1.numerator≤differences.1.denominator ∧
    1000000*pairL1 differences.2.numerator≤differences.2.denominator)
end CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
