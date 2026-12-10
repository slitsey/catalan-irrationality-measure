module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightResiduals.ModelMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightRegularity
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarHeight
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.G239CorrectionMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct
open G239

 theorem derivativeFunction_coordinate (p : Kernel.Poly) (hp : p.valid=true) (hb : p.bits=0)
    (s : ℝ) (z : ℂ) (he : (s:ℂ)=1/2+(z+z⁻¹)/4) :
    derivativeFunction p z=((deriv (fun r => (inputFunction p r).re) s:ℝ):ℂ) := by
  rw [inputFunction_re_deriv p hp hb s]
  unfold derivativeFunction
  rw [← he]
  have hv := Polynomial.eval_map_apply
    (p:=(realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative)
    (f:=Complex.ofRealHom) s
  change ((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative.map
    Complex.ofRealHom).eval (s:ℂ) =
      (((realPowerPolynomial (chebyshevPower (positiveChebyshev p))).derivative.eval s:ℝ):ℂ) at hv
  rw [hv]
  push_cast
  rfl

noncomputable def familyHeightTerms (t : NodeParameter) (n : ℕ)
    (u0 u1 u3 q0 q1 : Kernel.Poly) (s : ℝ) : List ℂ :=
  let d := familyData t
  let τ' := Loop.cubicDerivative d.w s
  let dq := fun p => ((deriv (fun r => (inputFunction p r).re) s:ℝ):ℂ)
  [(n:ℂ)*(inputFunction u0 s-inputFunction u3 s)*τ'+2*inputFunction q0 s+((s-1/2:ℝ):ℂ)*dq q0,
   (n:ℂ)*(inputFunction u1 s-d.yw-((s-1/2:ℝ):ℂ)*inputFunction u3 s)*τ'+dq q1]

 theorem heightFunctions_coordinate (t : NodeParameter) (n : ℕ) (u0 u1 u3 q0 q1 : Kernel.Poly)
    (h0 : u0.valid=true) (h1 : u1.valid=true) (h3 : u3.valid=true) (hq0 : q0.valid=true) (hq1 : q1.valid=true)
    (hb0 : u0.bits=0) (hb1 : u1.bits=0) (hb3 : u3.bits=0) (hqb0 : q0.bits=0) (hqb1 : q1.bits=0)
    (η : Fin 8 → ℝ)
    (hw : ∀ z : ℂ, (parameterFunctions unitBases unitCentre familyDelta).w η z=(familyData t).w)
    (hy : ∀ z : ℂ, (parameterFunctions unitBases unitCentre familyDelta).yw η z=(familyData t).yw)
    (s : ℝ) (z : ℂ) (hz : ‖z‖=1) (he : (s:ℂ)=1/2+(z+z⁻¹)/4) :
    (heightFunctions n u0 u1 u3 q0 q1).map (fun f => f η z)=familyHeightTerms t n u0 u1 u3 q0 q1 s := by
  have hcoord : (z+z⁻¹)/4=((s-1/2:ℝ):ℂ) := by push_cast; linear_combination -he
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  have hterms := H.heightTerms n
    (w:=(parameterFunctions unitBases unitCentre familyDelta).w)
    (yw:=(parameterFunctions unitBases unitCentre familyDelta).yw)
    (u0:=fun (_ : Fin 8 → ℝ) z => circleInput u0 z)
    (u1:=fun (_ : Fin 8 → ℝ) z => circleInput u1 z)
    (u3:=fun (_ : Fin 8 → ℝ) z => circleInput u3 z)
    (q0:=fun (_ : Fin 8 → ℝ) z => circleInput q0 z)
    (q1:=fun (_ : Fin 8 → ℝ) z => circleInput q1 z)
    (dq0:=fun (_ : Fin 8 → ℝ) z => derivativeFunction q0 z)
    (dq1:=fun (_ : Fin 8 → ℝ) z => derivativeFunction q1 z)
    (z:=(familyData t).w) (zw:=(familyData t).yw)
    (v0:=inputFunction u0 s) (v1:=inputFunction u1 s) (v3:=inputFunction u3 s)
    (r0:=inputFunction q0 s) (r1:=inputFunction q1 s)
    (dr0:=((deriv (fun r => (inputFunction q0 r).re) s:ℝ):ℂ))
    (dr1:=((deriv (fun r => (inputFunction q1 r).re) s:ℝ):ℂ))
    (hw z) (hy z) (circleInput_coordinate u0 h0 hb0 s z hz hcoord)
    (circleInput_coordinate u1 h1 hb1 s z hz hcoord)
    (circleInput_coordinate u3 h3 hb3 s z hz hcoord)
    (circleInput_coordinate q0 hq0 hqb0 s z hz hcoord)
    (circleInput_coordinate q1 hq1 hqb1 s z hz hcoord)
    (derivativeFunction_coordinate q0 hq0 hqb0 s z he)
    (derivativeFunction_coordinate q1 hq1 hqb1 s z he)
  have heval := list_evaluate_eq (fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z) hterms
  rw [scalar_heightTerms unitBases rfl rfl] at heval
  exact heval

#print axioms heightFunctions_coordinate
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals


