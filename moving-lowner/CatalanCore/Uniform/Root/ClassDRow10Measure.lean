module
public import CatalanCore.Uniform.Root.ClassDAffineGenericBridge
public import CatalanCore.Uniform.Root.ClassDAffineNamedCentres
import all CatalanCore.Uniform.Root.ClassDAffineNamedCentres
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecordCentres
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors
public import CatalanCore.Uniform.Root.ClassDRow10Generic.Value
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Filter Finset CatalanCore CatalanFrames.P6
open CatalanCore.Uniform.Bank.Plane1
open Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

theorem classDRow10_measure
    (a : ℕ) (T : ℚ) (ha : 1≤a) (hb : a≤4) (hT : T≠0) (hT1 : T≠-1) :
    let hSupport := (trigammaFifthsAffinePlane_preservesSupport a T ha hb).mpr ⟨hT,hT1⟩
    let data := trigammaFifthsAffinePlane_carrierData a T ha hb hSupport
    HasScaledDecayD (classDPositiveFamily (armOrderOneCarrier ((trigammaFifthsAffinePlane a).specialize T) data))
      (armOrderOneCarrier ((trigammaFifthsAffinePlane a).specialize T) data).nativeScale 2 (3.60144389) (7.378336) →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| := by
  intro hSupport data hDecay
  have hv := classDRow10_genericValue a ha hb
  have hValue : classDRow10GenericValue.eval=(-26766480892075663890374393/7454973230755896521195520:ℝ) := by
    norm_num [classDRow10GenericValue,R10A1Value,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  refine affineGenericMeasure (trigammaFifthsAffinePlane a) (trigammaFifthsAffinePlane_covers a ha hb) T hSupport
    data.covers hv data.lattice data.degree_ge data.degree_le hDecay
    (c := (1:ℚ)) (by norm_num) ?_ ?_ ?_ ?_
  · exact affineRow10Centre a T ha hb hSupport data
  all_goals norm_num [hValue]
#print axioms classDRow10_measure
end CatalanCore.Uniform.ClassD
