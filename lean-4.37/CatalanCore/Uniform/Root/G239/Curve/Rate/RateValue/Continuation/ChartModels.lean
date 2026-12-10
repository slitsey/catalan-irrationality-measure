module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartRelations
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.UnitArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ArithmeticMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def chartInput (bases : Powers) (p : Kernel.Poly) (z : ℂ) : ℂ :=
  (Packed.kernelPolynomial p).eval₂ GaussianInt.toComplex z/
    ((Powers.value ⟨1,0,0,1⟩ bases:ℕ):ℂ)/z^p.pole

def valuesList (v : Arithmetic.Values) : List Jet :=
  [v.residual,v.inverseDefect,v.quadratic,v.cubic,v.quartic]

theorem rootValues_models {n : ℕ} {bases : Powers} {width scale : ℕ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (ha2 : bases.a=2) (hw : 0<width) (hs : 0<scale)
    (d : NormalizedData Jet) (e : NormalizedData ((Fin n → ℝ) → ℂ → ℂ))
    (v : List Jet) (fs : List ((Fin n → ℝ) → ℂ → ℂ))
    (hd1 : Nonempty (d.a1.Realizes n bases width scale e.a1))
    (hd2 : Nonempty (d.a2.Realizes n bases width scale e.a2))
    (hd3 : Nonempty (d.a3.Realizes n bases width scale e.a3))
    (hb1 : Nonempty (d.b1.Realizes n bases width scale e.b1))
    (hb2 : Nonempty (d.b2.Realizes n bases width scale e.b2))
    (hv : List.Forall₂ (fun p f => Nonempty (p.Realizes n bases width scale f)) v fs)
    (a h : Poly) (af hf : ℂ → ℂ) (ham : Realizes bases width a af) (hhm : Realizes bases width h hf)
    (k : Fin 4) (power : ℕ) (U J : Kernel.Poly) (hU : U.valid=true) (hJ : J.valid=true) :
    List.Forall₂ (fun p f => Nonempty (p.Realizes n bases width scale f))
      (valuesList (Arithmetic.rootValues n bases width scale d v k a h power U J))
      (Source.chartTerms (parameterOperations n bases) e fs k (fun _ => af) (fun _ => hf) power
        (fun _ => chartInput bases U) (fun _ => chartInput bases J)) := by
  have H := jetOperations_relates n bases width scale ha hb hc hd ha2 hs
  have hm := Source.chartTerms_rel H hd1 hd2 hd3 hb1 hb2 hv
    ⟨Jet.Realizes.constant n ham (Powers.value_pos bases _ ha hb hc hd) hs⟩
    ⟨Jet.Realizes.constant n hhm (Powers.value_pos bases _ ha hb hc hd) hs⟩
    ⟨Jet.Realizes.constant n (realizes_input bases width U ⟨1,0,0,1⟩ hw hU)
      (Powers.value_pos bases _ ha hb hc hd) hs⟩
    ⟨Jet.Realizes.constant n (realizes_input bases width J ⟨1,0,0,1⟩ hw hJ)
      (Powers.value_pos bases _ ha hb hc hd) hs⟩ k power
  exact hm

#print axioms rootValues_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
