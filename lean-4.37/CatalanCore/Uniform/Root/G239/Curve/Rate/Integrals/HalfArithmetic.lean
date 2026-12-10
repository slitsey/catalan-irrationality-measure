module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Integral of T_k(2s-1) over 0 <= s <= 1/2 as a signed rational pair. -/
def halfWeight (k : ℕ) : ℤ×ℕ :=
  if k=0 then (1,2) else if k=1 then (-1,4) else
  if k%2=0 then (-1,2*(k*k-1)) else
    (1+(if k%4=3 then (k:ℤ) else -(k:ℤ)),2*(k*k-1))

/-- Each coefficient contribution is rounded down on the supplied odd grid. -/
def halfSum (width scale den pole : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0,_,_ => 0
  | count+1,index,re =>
    let base : ℤ := (2^width:ℕ)
    let rr := (re+base/2)%base-base/2
    let w := halfWeight ((index:ℤ)-(pole:ℤ)).natAbs
    rr*(scale:ℤ)*w.1/((den*w.2:ℕ):ℤ)+
      halfSum width scale den pole count (index+1) ((re-rr)/base)

def halfLower (bases : Powers) (width scale : ℕ) (p : Poly) : ℤ :=
  if p.cap=0 then 0 else
    halfSum width scale (p.denominator.value bases) p.pole (2*p.pole+1) 0 p.numerator.1

def halfUpper (bases : Powers) (width scale : ℕ) (p : Poly) : ℤ :=
  if p.cap=0 then 0 else halfLower bases width scale p+(2*p.pole+1:ℕ)

def halfAbsUpper (bases : Powers) (width scale : ℕ) (p : Poly) : ℕ :=
  let lo := halfLower bases width scale p
  let hi := if p.cap=0 then 0 else lo+(2*p.pole+1:ℕ)
  max lo.natAbs hi.natAbs

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

