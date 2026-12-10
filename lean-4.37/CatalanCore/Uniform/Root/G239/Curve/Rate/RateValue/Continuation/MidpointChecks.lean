module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Data
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightCheck
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

def midpointRational (p : Kernel.Poly) : ℚ×ℚ :=
  let v := midpointRaw p
  ((v.1:ℚ)/(2*(unitScale:ℚ)),(v.2:ℚ)/(2*(unitScale:ℚ)))

def halfMiddleRational : Fin 4 → ℚ×ℚ :=
  let u0 := midpointRational Arithmetic.H0.approximation
  let u1 := midpointRational Arithmetic.H1.approximation
  let u2 := midpointRational Arithmetic.H2.approximation
  let c0 := (-(89/232:ℚ)*8/85+u0.1/4,(89/232:ℚ)*36/85+u0.2/4)
  let c1 := (-(279/232:ℚ)*8/85+u1.1/4,(279/232:ℚ)*36/85+u1.2/4)
  let c2 := (u2.1/4,u2.2/4)
  fun k => if k=0 then c0 else if k=1 then c1 else if k=2 then c2 else
    (-(683/841:ℚ)-c0.1-c1.1-c2.1,(3235/1682:ℚ)-c0.2-c1.2-c2.2)

theorem half_middle_separation_checked :
    (1/100:ℚ)<(halfMiddleRational 3).1-(halfMiddleRational 0).1 ∧
    (1/100:ℚ)<(halfMiddleRational 3).1-(halfMiddleRational 1).1 ∧
    (1/100:ℚ)<(halfMiddleRational 3).2-(halfMiddleRational 2).2 := by
  decide +kernel

#print axioms half_middle_separation_checked
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
