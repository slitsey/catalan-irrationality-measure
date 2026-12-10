module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RootTimeBounds
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralRounding
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.Errors
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic

theorem integrandValue_realizes (bases : Powers) (width scale : ℕ)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (ha2 : bases.a=2) (hdS : bases.d=scale) (hw : 0<width)
    (u v : Kernel.Poly) (hub : u.bits=0) (hvb : v.bits=0)
    (hu : u.valid=true) (hv : v.valid=true) :
    CurveRealizes bases width (integrandValue bases width u v)
      (approximateIntegrand (seedTime scale u) (seedTime scale v)) := by
  let r := curve_operations_rel bases width ha hb hc hd ha2
  have hU := curveRealizes_seed bases width scale ha2 hdS u hub hw hu
  have hV := curveRealizes_seed bases width scale ha2 hdS v hvb hw hv
  have h := r.mul (r.add (r.constant (6,0) ⟨0,0,0,0⟩)
    (r.mul (r.constant (-8,-16) ⟨0,0,0,0⟩) r.coordinate)) (r.add hU (r.neg hV))
  apply h.congr
  intro s hs
  simp [timeOperations,Powers.value,GaussianInt.toComplex_def',highPathDeriv,approximateIntegrand]
  ring

theorem CurveRealizes.integral_error {bases : Powers} {width scale : ℕ} {p : Poly} {f : ℝ → ℂ}
    (h : CurveRealizes bases width p f) (hscale : 0<scale)
    (hstate : p.stateCheck width=true)
    (hden : p.denominator.value bases=2^p.denominator.a*scale) :
    |((integralRounded width p).1 : ℝ)/(scale : ℝ)-(∫s in (0 : ℝ)..1,f s).re| ≤
      (2^p.readDepth : ℕ)/(scale : ℝ) := by
  obtain ⟨g,⟨P,henc,hval⟩,hcoord⟩ := h
  apply rounded_integral_error bases width p P scale hscale henc hstate hden f
  intro s hs z hz he
  rw [← hcoord s hs z hz he,hval z hz]

#print axioms integrandValue_realizes
#print axioms CurveRealizes.integral_error
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
