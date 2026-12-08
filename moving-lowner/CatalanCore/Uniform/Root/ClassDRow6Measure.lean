module
public import CatalanCore.Uniform.Root.ClassDAffineGenericBridge
public import CatalanCore.Uniform.Root.ClassDAffineNamedCentres
import all CatalanCore.Uniform.Root.ClassDAffineNamedCentres
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecordCentres
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Value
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

theorem classDRow6_measure
    (s T : ℚ) (hs : s=1/3 ∨ s=2/3) (hT : T≠0) (hT1 : T≠-1) :
    let hSupport := (chiThreeAffinePlane_preservesSupport s T hs).mpr ⟨hT,hT1⟩
    let data := chiThreeAffinePlane_carrierData s T hs hSupport
    HasScaledDecayD (classDPositiveFamily (armOrderOneCarrier ((chiThreeAffinePlane s).specialize T) data))
      (armOrderOneCarrier ((chiThreeAffinePlane s).specialize T) data).nativeScale 2 (3.894529) (7.0904) →
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2 + (if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| := by
  intro hSupport data hDecay
  have hv := classDRow6_genericValue s hs
  have hValue : classDRow6GenericValue.eval=(-50759742035930269/14626237641523200:ℝ) := by
    norm_num [classDRow6GenericValue,R6S13Value,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  refine affineGenericMeasure (chiThreeAffinePlane s) (chiThreeAffinePlane_covers s hs) T hSupport
    data.covers hv data.lattice data.degree_ge data.degree_le hDecay
    (c := (if s=1/3 then 9/2 else -9/2 : ℚ)) (by split <;> norm_num) ?_ ?_ ?_ ?_
  · exact affineRow6Centre s T hs hSupport data
  all_goals norm_num [hValue]
#print axioms classDRow6_measure
end CatalanCore.Uniform.ClassD
