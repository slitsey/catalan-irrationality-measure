module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.FamilyNewton
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartRoots
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfDefs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z3Checks
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

def halfInput (i : Fin 3) : Kernel.Poly :=
  (![Arithmetic.H0.approximation,Arithmetic.H1.approximation,Arithmetic.H2.approximation] : Fin 3 → Kernel.Poly) i

def halfInverse (i : Fin 3) : Kernel.Poly :=
  (![Arithmetic.H0.inverse,Arithmetic.H1.inverse,Arithmetic.H2.inverse] : Fin 3 → Kernel.Poly) i

def halfThresholds (i : Fin 3) : Arithmetic.Thresholds :=
  (![Arithmetic.H0.thresholds,Arithmetic.H1.thresholds,Arithmetic.H2.thresholds] : Fin 3 → Arithmetic.Thresholds) i

theorem halfUnit_checked (i : Fin 3) :
    Arithmetic.unitCheck 4 unitBases 2048 unitScale Arithmetic.Representative.normalized
      Arithmetic.Representative.parameters i.castSucc (Poly.constant (1,0) ⟨1,0,0,0⟩)
        (Poly.constant (5,0) ⟨2,0,0,0⟩) 1 (halfInput i) (halfInverse i) (halfThresholds i)=true := by
  fin_cases i
  · exact Arithmetic.H0.checked
  · exact Arithmetic.H1.checked
  · exact Arithmetic.H2.checked

theorem halfUnit_thresholds (i : Fin 3) : thresholdConditions (halfThresholds i) := by
  fin_cases i <;> norm_num [thresholdConditions,thresholdSum,halfThresholds,
    Arithmetic.H0.thresholds,Arithmetic.H1.thresholds,Arithmetic.H2.thresholds]

theorem halfAnchor_realizes : Realizes unitBases 2048 (Poly.constant (1,0) ⟨1,0,0,0⟩)
    (fun _ => ((1/2:ℝ):ℂ)) := by
  convert realizes_constant unitBases 2048 (1,0) ⟨1,0,0,0⟩ using 1 <;>
    norm_num [Powers.value,unitBases,GaussianInt.toComplex_def']

theorem chartHeight_realizes : Realizes unitBases 2048 (Poly.constant (5,0) ⟨2,0,0,0⟩)
    (fun _ => ((5/4:ℝ):ℂ)) := by
  convert realizes_constant unitBases 2048 (5,0) ⟨2,0,0,0⟩ using 1 <;>
    norm_num [Powers.value,unitBases,GaussianInt.toComplex_def']

noncomputable def halfModel (t : NodeParameter) (i : Fin 3) :
    ChartRootModel (familyData t) i.castSucc (1/2) (5/4) 1 (halfInput i) :=
  chartRootModel (familyData t) i.castSucc (1/2) (5/4) 1 (halfInput i)
    (family_chart_newton t i.castSucc (Poly.constant (1,0) ⟨1,0,0,0⟩)
      (Poly.constant (5,0) ⟨2,0,0,0⟩) (1/2) (5/4) halfAnchor_realizes chartHeight_realizes
      1 (halfInput i) (halfInverse i) (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)
      (halfThresholds i) (halfUnit_checked i) (halfUnit_thresholds i))


#print axioms halfModel
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
