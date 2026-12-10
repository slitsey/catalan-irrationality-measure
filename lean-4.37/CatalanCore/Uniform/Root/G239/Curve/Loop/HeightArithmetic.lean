module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

/-- Compact digits are read only over their explicit live coefficient range. -/
def readIntegers (width : ℕ) : ℕ → ℕ → List ℤ
  | 0,_ => []
  | n+1,x => (((x%2^width:ℕ):ℤ)-((2^(width-1):ℕ):ℤ)) :: readIntegers width n (x >>> width)

def packIntegers (width : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::p => a+(2^width:ℕ)*packIntegers width p

def integerMass : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs+integerMass p

def skewCoefficients (pole : ℕ) : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a::p, j => ((j:ℤ)-(pole:ℤ))*a :: skewCoefficients pole p (j+1)

/-- Exact division by X²-1, retaining the final two remainder entries. -/
def divideSquareMinusOne : List ℤ → ℤ → ℤ → List ℤ
  | [], _, _ => []
  | a::p, prev2, prev1 =>
    let q := prev2-a
    q :: divideSquareMinusOne p prev1 q

def realDerivative (width : ℕ) (p : Kernel.Poly) : Poly×Bool :=
  if p.pole=0 then (Poly.constant (0,0),true) else
    let cs := readIntegers p.width p.count p.packed.1
    let qs := divideSquareMinusOne (skewCoefficients p.pole cs 0) 0 0
    let coeffs := (qs.take (p.count-2)).map (fun a => 4*a)
    (⟨(packIntegers width coeffs,0),⟨1,0,0,1⟩,p.pole-1,integerMass coeffs⟩,
      decide (qs.drop (p.count-2)=[0,0]))

def positiveChebyshev (p : Kernel.Poly) : List ℤ :=
  match (readIntegers p.width p.count p.packed.1).drop p.pole with
  | [] => []
  | a::cs => a :: cs.map (fun b => 2*b)

def intAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a::as, b => match b with
    | [] => a::as
    | c::bs => (a+c)::intAdd as bs

def intScale (a : ℤ) (p : List ℤ) : List ℤ := p.map (fun b => a*b)

/-- Power coefficients in the variable 2s; factoring this power of two avoids structured large states. -/
def chebyshevPowerAux : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | [], _, _, acc => acc
  | a::cs, prev, current, acc =>
    let next := intAdd (intAdd (intScale (-2) current) (0::intScale 2 current)) (intScale (-1) prev)
    chebyshevPowerAux cs current next (intAdd acc (intScale a prev))

def chebyshevPower (cs : List ℤ) : List ℤ := chebyshevPowerAux cs [1] [-1,1] []

/-- The multiplicative binomial recurrence, shared along each live row. -/
def binomialRow (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | count+1,j,c => c :: binomialRow n count (j+1) (c*(n-j)/(j+1))

def splitTwos : ℕ → ℕ → ℕ×ℕ
  | 0,n => (0,n)
  | fuel+1,n =>
    if n%2=0 then
      let rest := splitTwos fuel (n/2)
      (rest.1+1,rest.2)
    else (0,n)

def maximum : List ℕ → ℕ
  | [] => 0
  | a::as => max a (maximum as)

def commonDenominator (N : ℕ) (ds : List ℕ) : ℕ :=
  let parts := ds.map (splitTwos (N+1))
  2^(maximum (parts.map Prod.fst))*(parts.map Prod.snd).prod

/-- Horner in 2 keeps coefficient factors 2^j out of the intermediate literals. -/
def bernsteinInteger : List ℤ → List ℕ → List ℕ → ℤ
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | a::as,c::cs,w::ws => a*(c:ℤ)*(w:ℤ)+2*bernsteinInteger as cs ws

def bernsteinCheck (scale N : ℕ) (p : Kernel.Poly) (lower : ℕ) : Bool :=
  let power := chebyshevPower (positiveChebyshev p)
  let denominators := binomialRow N power.length 0 1
  let D := commonDenominator N denominators
  let weights := denominators.map (fun d => D/d)
  p.valid && decide (0<scale ∧ power.length≤N+1 ∧ 0<D) &&
    denominators.all (fun d => decide (0<d ∧ D%d=0)) &&
    (List.range (N+1)).all (fun k =>
      decide (((lower*2*scale*D:ℕ):ℤ)≤
        bernsteinInteger power (binomialRow k (min power.length (k+1)) 0 1) weights))

end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
