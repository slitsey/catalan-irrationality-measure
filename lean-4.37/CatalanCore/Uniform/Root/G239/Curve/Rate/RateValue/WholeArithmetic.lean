module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNorm

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Exact integral weight of T_k(2s-1) on the whole unit interval. -/
def weight (k : ℕ) : ℤ×ℕ :=
  if k=0 then (1,1) else if k%2=0 then (-1,k*k-1) else (0,1)

/-- Structural balanced coefficient read with independent outward rounding. -/
def sum (width scale den pole : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0,_,_ => 0
  | count+1,index,value =>
    let base : ℤ := (2^width:ℕ)
    let c := (value+base/2)%base-base/2
    let w := weight ((index:ℤ)-(pole:ℤ)).natAbs
    c*(scale:ℤ)*w.1/((den*w.2:ℕ):ℤ)+
      sum width scale den pole count (index+1) ((value-c)/base)

def lower (bases : Powers) (width scale : ℕ) (p : Poly) : ℤ :=
  if p.cap=0 then 0 else
    sum width scale (p.denominator.value bases) p.pole (2*p.pole+1) 0 p.numerator.1

def boundsCheck (bases : Powers) (width scale : ℕ) (p : Poly)
    (lo hi : ℤ) (den : ℕ) : Bool :=
  let value := lower bases width scale p
  let count := if p.cap=0 then 0 else 2*p.pole+1
  decide (0<den ∧ p.stateCheck width=true ∧
    lo*(scale:ℤ)≤value*(den:ℤ) ∧
    (value+(count:ℤ))*(den:ℤ)≤hi*(scale:ℤ))

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
