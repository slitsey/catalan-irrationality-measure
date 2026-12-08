module
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecordCentres
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineClassDCarrier
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePlaneDescriptors
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.ClassD
open Filter Finset CatalanCore CatalanFrames.P6
open CatalanCore.Uniform.Bank.Plane1
open Content.Generic.HOL Content.Generic.UR
private theorem affineRow6Centre (s T : ℚ) (hs : s=1/3 ∨ s=2/3)
    (hSupport : (chiThreeAffinePlane s).PreservesSupport T) (data : ArmOrderOneCarrierData ((chiThreeAffinePlane s).specialize T)) :
    (armOrderOneCarrier ((chiThreeAffinePlane s).specialize T) data).centre=((if s=1/3 then 9/2 else -9/2 : ℚ):ℝ)*(chi3L2 + (if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2) := by
  have ht : (chiThreeAffinePlane s).collectedTerms=planeWeights s := by
    rcases hs with rfl | rfl <;> decide +kernel
  have hl := affinePlane_specializedTerms (chiThreeAffinePlane s) s T hSupport ht
  have ho : ∀ t∈((chiThreeAffinePlane s).specialize T).collectedTerms, t.2.1=1 := by simp [hl]
  have hc : (armOrderOneCarrier ((chiThreeAffinePlane s).specialize T) data).centre=
      hurwitzTail2 s+(T:ℝ)*hurwitzTail2 (1/2)+((-1-T:ℚ):ℝ)*hurwitzTail2 1 := by
    rw [armOrderOneCarrier_centre _ data ho,hl]
    simp [add_assoc]
  rw [hc]
  rcases hs with rfl | rfl
  all_goals
    norm_num [hurwitz_third_pi,hurwitz_two_thirds_pi,hurwitz_half_pi,hurwitz_one_pi]
    ring


#print axioms affineRow6Centre
private theorem affineRow10Centre (a : ℕ) (T : ℚ) (ha : 1≤a) (hb : a≤4)
    (hSupport : (trigammaFifthsAffinePlane a).PreservesSupport T) (data : ArmOrderOneCarrierData ((trigammaFifthsAffinePlane a).specialize T)) :
    (armOrderOneCarrier ((trigammaFifthsAffinePlane a).specialize T) data).centre=((1:ℚ):ℝ)*(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2) := by
  have ht : (trigammaFifthsAffinePlane a).collectedTerms=planeWeights ((a:ℚ)/5) := by
    interval_cases a <;> decide +kernel
  have hl := affinePlane_specializedTerms (trigammaFifthsAffinePlane a) ((a:ℚ)/5) T hSupport ht
  have ho : ∀ t∈((trigammaFifthsAffinePlane a).specialize T).collectedTerms, t.2.1=1 := by simp [hl]
  have hc : (armOrderOneCarrier ((trigammaFifthsAffinePlane a).specialize T) data).centre=
      hurwitzTail2 ((a:ℚ)/5)+(T:ℝ)*hurwitzTail2 (1/2)+((-1-T:ℚ):ℝ)*hurwitzTail2 1 := by
    rw [armOrderOneCarrier_centre _ data ho,hl]
    simp [add_assoc]
  rw [hc]
  norm_num [hurwitz_half_pi,hurwitz_one_pi]
  ring


#print axioms affineRow10Centre
end CatalanCore.Uniform.ClassD
