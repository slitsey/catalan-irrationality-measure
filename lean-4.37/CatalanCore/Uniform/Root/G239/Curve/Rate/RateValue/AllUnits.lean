module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.RepresentativeChecks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.M2Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z2Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z3Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.O2Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.O3Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PathValues
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.CheckedBounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Arithmetic

def rateUnitInput : Fin 9 → Kernel.Poly :=
  ![Representative.approximation,M2.approximation,H0.approximation,H1.approximation,H2.approximation,
    Z2.approximation,Z3.approximation,O2.approximation,O3.approximation]
def rateUnitInverse : Fin 9 → Kernel.Poly :=
  ![Representative.inverse,M2.inverse,H0.inverse,H1.inverse,H2.inverse,
    Z2.inverse,Z3.inverse,O2.inverse,O3.inverse]
def rateUnitThresholds : Fin 9 → Thresholds :=
  ![Representative.thresholds,M2.thresholds,H0.thresholds,H1.thresholds,H2.thresholds,
    Z2.thresholds,Z3.thresholds,O2.thresholds,O3.thresholds]
def rateUnitAnchor : Fin 9 → Poly :=
  ![Poly.constant (-2,0),Poly.constant (-2,0),Poly.constant (1,0) ⟨1,0,0,0⟩,
    Poly.constant (1,0) ⟨1,0,0,0⟩,Poly.constant (1,0) ⟨1,0,0,0⟩,
    Poly.constant (0,0),Poly.constant (0,0),Poly.constant (1,0),Poly.constant (1,0)]
def rateUnitHeight : Poly := Poly.constant (5,0) ⟨2,0,0,0⟩

theorem rateUnit_checked (i : Fin 9) :
    unitCheck 4 unitBases 2048 unitScale Representative.normalized Representative.parameters
      (ratePathSheet i) (rateUnitAnchor i) rateUnitHeight (ratePathPower i)
      (rateUnitInput i) (rateUnitInverse i) (rateUnitThresholds i)=true := by
  fin_cases i
  · exact Representative.representative_checked
  · exact M2.checked
  · exact H0.checked
  · exact H1.checked
  · exact H2.checked
  · exact Z2.checked
  · exact Z3.checked
  · exact O2.checked
  · exact O3.checked

theorem rateUnit_thresholds (i : Fin 9) :
    Continuation.thresholdSum (rateUnitThresholds i).residual≤1/100000 ∧
    Continuation.thresholdSum (rateUnitThresholds i).inverseDefect≤1/100 ∧
    Continuation.thresholdSum (rateUnitThresholds i).quadratic≤12 ∧
    Continuation.thresholdSum (rateUnitThresholds i).cubic≤17 ∧
    Continuation.thresholdSum (rateUnitThresholds i).quartic≤15 := by
  fin_cases i <;> norm_num [rateUnitThresholds,Continuation.thresholdSum,
    Representative.thresholds,M2.thresholds,H0.thresholds,H1.thresholds,H2.thresholds,
    Z2.thresholds,Z3.thresholds,O2.thresholds,O3.thresholds]

theorem rateUnit_bits (i : Fin 9) : (rateUnitInput i).bits=0 ∧ (rateUnitInverse i).bits=0 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

#print axioms rateUnit_checked
#print axioms rateUnit_thresholds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
