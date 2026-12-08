module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDPureCarrier

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Filter
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- Exact physical-lattice and N02 degree conditions for the
order-one records. -/
structure ArmOrderOneCarrierData (D : TranslatedArmDesign) : Prop where
  covers : D.Covers
  lattice : ArmCarrierLattice D
  degree_ge : 2 ≤ (armRationalCarrier D covers lattice).effectiveStepDegree
  degree_le : (armRationalCarrier D covers lattice).effectiveStepDegree / 2 ≤ D.depth

noncomputable abbrev armOrderOneCarrier (D : TranslatedArmDesign) (h : ArmOrderOneCarrierData D) :
    ClassDDesign :=
  armClassDCarrier D h.covers h.lattice

theorem chiThreeShiftPi2Over9CarrierData (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    ArmOrderOneCarrierData (chiThreeShiftPi2Over9Arm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem chiThreeShiftPi2Over18CarrierData (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    ArmOrderOneCarrierData (chiThreeShiftPi2Over18Arm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem chiThreeShiftPi2Over27CarrierData (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    ArmOrderOneCarrierData (chiThreeShiftPi2Over27Arm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem chiThreeShiftTwoPi2Over27CarrierData (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    ArmOrderOneCarrierData (chiThreeShiftTwoPi2Over27Arm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem trigammaSixthsCarrierData (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    ArmOrderOneCarrierData (trigammaSixthsArm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem trigammaFifthsSubZeta2CarrierData (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ArmOrderOneCarrierData (trigammaFifthsSubZeta2Arm a) := by
  interval_cases a <;> exact
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem trigammaFifthsSubHalfPi2CarrierData (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ArmOrderOneCarrierData (trigammaFifthsSubHalfPi2Arm a) := by
  interval_cases a <;> exact
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem trigammaSeventhsSubZeta2CarrierData (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) :
    ArmOrderOneCarrierData (trigammaSeventhsSubZeta2Arm a) := by
  interval_cases a <;> exact
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fourTrigammaFifthsSubPi2CarrierData (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ArmOrderOneCarrierData (c5TranslatedArm a) := by
  interval_cases a <;> exact
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem threeTrigammaFifthsSubSevenPi2Over6CarrierData (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    ArmOrderOneCarrierData (c5bTranslatedArm a) := by
  interval_cases a <;> exact
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem catalanTwentyFourShiftThirteenPi2Over6CarrierData (s : ℚ) (hs : s = 1/4 ∨ s = 3/4) :
    ArmOrderOneCarrierData (kstarTranslatedArm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem catalanShiftFivePi2Over48CarrierData (s : ℚ) (hs : s = 1/4 ∨ s = 3/4) :
    ArmOrderOneCarrierData (catalanShiftFivePi2Over48Arm s) := by
  rcases hs with hs | hs <;> subst s
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem zeta2TranslatedCarrierData :
    ArmOrderOneCarrierData zeta2TranslatedArm := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end CatalanCore.Uniform.ClassD
