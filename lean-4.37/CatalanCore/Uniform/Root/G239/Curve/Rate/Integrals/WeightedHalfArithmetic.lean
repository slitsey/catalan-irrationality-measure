module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfArithmetic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def weightedHalfWeight (right : Bool) (k : ℕ) : ℤ×ℕ :=
  let w := halfWeight k
  if right && k%2=1 then (-w.1,w.2) else w

def weightedHalfSum (right : Bool) (width scale den pole : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0,_,_ => 0
  | count+1,index,re =>
    let base : ℤ := (2^width : ℕ)
    let rr := (re+base/2)%base-base/2
    let w := weightedHalfWeight right ((index : ℤ)-(pole : ℤ)).natAbs
    rr*(scale : ℤ)*w.1/((den*w.2 : ℕ) : ℤ)+
      weightedHalfSum right width scale den pole count (index+1) ((re-rr)/base)

def weightedHalfLower (right : Bool) (bases : Powers) (width scale : ℕ) (p : Poly) : ℤ :=
  if p.cap=0 then 0 else weightedHalfSum right width scale (p.denominator.value bases)
    p.pole (2*p.pole+1) 0 p.numerator.1

def weightedHalfUpper (right : Bool) (bases : Powers) (width scale : ℕ) (p : Poly) : ℤ :=
  weightedHalfLower right bases width scale p+(if p.cap=0 then 0 else (2*p.pole+1 : ℕ))

def joinedHalfAbsUpper (bases : Powers) (width scale : ℕ) (p q : Poly) : ℕ :=
  max (weightedHalfLower false bases width scale p+weightedHalfLower true bases width scale q).natAbs
    (weightedHalfUpper false bases width scale p+weightedHalfUpper true bases width scale q).natAbs

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
