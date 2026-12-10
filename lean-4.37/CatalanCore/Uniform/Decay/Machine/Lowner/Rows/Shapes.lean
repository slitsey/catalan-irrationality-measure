module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.PoleTable
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Planes
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.Uniform.Content.Shape

theorem row1_shape  :
    (row1Design ).blocks=altGeom (2*(27/160)) (by norm_num) ∧
    (row1Design ).blocks.totalMass=(187/160) ∧
    poleTable (row1Design )=[(2/3,1,-2/9,0),(1/2,1,1/3,13/180),(1,1,-1/9,12/91)] ∧
    (∀ j,((row1Design ).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    decide +kernel +revert
  · change (armRationalCarrier (chi3PureTranslatedArm) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    decide +kernel +revert
  · decide +kernel +revert

#print axioms row1_shape

theorem row3_shape (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    (row3Design s hs).blocks=altGeom (2*(7/87)) (by norm_num) ∧
    (row3Design s hs).blocks.totalMass=(94/87) ∧
    poleTable (row3Design s hs)=[(s,1,4,0),(1/2,1,-3,15/236),(1,1,-1,15/118)] ∧
    (∀ j,((row3Design s hs).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · change (armRationalCarrier (chiThreeShiftPi2Over18Arm s) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · rcases hs with rfl | rfl <;> decide +kernel +revert

#print axioms row3_shape

theorem row4_shape (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    (row4Design s hs).blocks=altGeom (2*(7/87)) (by norm_num) ∧
    (row4Design s hs).blocks.totalMass=(94/87) ∧
    poleTable (row4Design s hs)=[(s,1,1,0),(1/2,1,-2,2/63),(1,1,1,15/118)] ∧
    (∀ j,((row4Design s hs).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · change (armRationalCarrier (chiThreeShiftPi2Over27Arm s) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · rcases hs with rfl | rfl <;> decide +kernel +revert

#print axioms row4_shape

theorem row5_shape (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    (row5Design s hs).blocks=altGeom (2*(7/87)) (by norm_num) ∧
    (row5Design s hs).blocks.totalMass=(94/87) ∧
    poleTable (row5Design s hs)=[(s,1,2,0),(1/2,1,-1,2/63),(1,1,-1,15/118)] ∧
    (∀ j,((row5Design s hs).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · change (armRationalCarrier (chiThreeShiftTwoPi2Over27Arm s) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · rcases hs with rfl | rfl <;> decide +kernel +revert

#print axioms row5_shape

theorem row7_shape (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    (row7Design s hs).blocks=altGeom (2*(5/54)) (by norm_num) ∧
    (row7Design s hs).blocks.totalMass=(59/54) ∧
    poleTable (row7Design s hs)=[(s,1,10,0),(1/2,1,-3,6/119),(1,1,-7,36/251)] ∧
    (∀ j,((row7Design s hs).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · change (armRationalCarrier (trigammaSixthsArm s) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · rcases hs with rfl | rfl <;> decide +kernel +revert

#print axioms row7_shape

theorem row8_shape (a : ℕ) (ha : 1≤a) (hb : a≤4) :
    (row8Design a ha hb).blocks=altGeom (2*(13/164)) (by norm_num) ∧
    (row8Design a ha hb).blocks.totalMass=(177/164) ∧
    poleTable (row8Design a ha hb)=[((a:ℚ)/5,1,1,0),(1,1,-1,9/43)] ∧
    (∀ j,((row8Design a ha hb).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    interval_cases a <;> decide +kernel +revert
  · change (armRationalCarrier (trigammaFifthsSubZeta2Arm a) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    interval_cases a <;> decide +kernel +revert
  · interval_cases a <;> decide +kernel +revert

#print axioms row8_shape

theorem row9_shape (a : ℕ) (ha : 1≤a) (hb : a≤4) :
    (row9Design a ha hb).blocks=altGeom (2*(5/78)) (by norm_num) ∧
    (row9Design a ha hb).blocks.totalMass=(83/78) ∧
    poleTable (row9Design a ha hb)=[((a:ℚ)/5,1,1,0),(1/2,1,-1,12/253)] ∧
    (∀ j,((row9Design a ha hb).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    interval_cases a <;> decide +kernel +revert
  · change (armRationalCarrier (trigammaFifthsSubHalfPi2Arm a) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    interval_cases a <;> decide +kernel +revert
  · interval_cases a <;> decide +kernel +revert

#print axioms row9_shape

theorem row12_shape (a : ℕ) (ha : 1≤a) (hb : a≤4) :
    (row12Design a ha hb).blocks=altGeom (2*(1/14)) (by norm_num) ∧
    (row12Design a ha hb).blocks.totalMass=(15/14) ∧
    poleTable (row12Design a ha hb)=[((a:ℚ)/5,1,4,0),(1/2,1,-1,1/25),(1,1,-3,1/7)] ∧
    (∀ j,((row12Design a ha hb).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    interval_cases a <;> decide +kernel +revert
  · change (armRationalCarrier (c5TranslatedArm a) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    interval_cases a <;> decide +kernel +revert
  · interval_cases a <;> decide +kernel +revert

#print axioms row12_shape

theorem row13_shape (a : ℕ) (ha : 1≤a) (hb : a≤4) :
    (row13Design a ha hb).blocks=altGeom (2*((1/14))) (by norm_num) ∧
    (row13Design a ha hb).blocks.totalMass=((15/14)) ∧
    poleTable (row13Design a ha hb)=[((a:ℚ)/5,1,3,0),(1/2,1,-2,5/116),(1,1,-1,1/7)] ∧
    (∀ j,((row13Design a ha hb).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    interval_cases a <;> decide +kernel +revert
  · change (armRationalCarrier (c5bTranslatedArm a) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    interval_cases a <;> decide +kernel +revert
  · interval_cases a <;> decide +kernel +revert

#print axioms row13_shape

theorem row14_shape (s : ℚ) (hs : s=1/4 ∨ s=3/4) :
    (row14Design s hs).blocks=altGeom (2*(14/213)) (by norm_num) ∧
    (row14Design s hs).blocks.totalMass=(227/213) ∧
    poleTable (row14Design s hs)=[(s,1,3,0),(1/2,1,-1,7/211),(1,1,-2,4/27)] ∧
    (∀ j,((row14Design s hs).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · change (armRationalCarrier (kstarTranslatedArm s) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    rcases hs with rfl | rfl <;> decide +kernel +revert
  · rcases hs with rfl | rfl <;> decide +kernel +revert

#print axioms row14_shape

theorem row16_shape  :
    (row16Design ).blocks=altGeom (2*(159/1345)) (by norm_num) ∧
    (row16Design ).blocks.totalMass=(1504/1345) ∧
    poleTable (row16Design )=[(1/2,1,1,0),(1,1,-1,23653/158710)] ∧
    (∀ j,((row16Design ).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    decide +kernel +revert
  · change (armRationalCarrier (zeta2TranslatedArm) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    decide +kernel +revert
  · decide +kernel +revert

#print axioms row16_shape

theorem row17_shape  :
    (row17Design ).blocks=altGeom (2*(73/503)) (by norm_num) ∧
    (row17Design ).blocks.totalMass=(576/503) ∧
    poleTable (row17Design )=[(1,2,-1,50/503)] ∧
    (∀ j,((row17Design ).pole j).headError=0) := by
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    decide +kernel +revert
  · change (armRationalCarrier (zeta3TranslatedArm) _ _).blocks.totalMass=_
    rw [descriptor_mass]
    decide +kernel +revert
  · decide +kernel +revert

#print axioms row17_shape

/-- Base geometry for row 6; affineSolvingCurve reuses it at every nondegenerate slope. -/
theorem row6_base_shape (s : ℚ) (hs : s=1/3 ∨ s=2/3) :
    let D := row6Design s 1 hs (by norm_num) (by norm_num)
    D.blocks=altGeom (7/32) (by norm_num) ∧ D.blocks.totalMass=71/64 ∧
    poleTable D=[(s,1,1,0),(1/2,1,1,13/238),(1,1,-2,13/96)] ∧
    (∀ j,(D.pole j).headError=0) := by
  dsimp only
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    rcases hs with rfl|rfl <;> decide +kernel
  · change (armRationalCarrier _ _ _).blocks.totalMass=_
    rw [descriptor_mass]
    rcases hs with rfl|rfl <;> decide +kernel
  · rcases hs with rfl|rfl <;> decide +kernel

/-- Base geometry for row 10, simultaneously for every numerator. -/
theorem row10_base_shape (a : ℕ) (ha : 1≤a) (hb : a≤4) :
    let D := row10Design a 1 ha hb (by norm_num) (by norm_num)
    D.blocks=altGeom (1/8) (by norm_num) ∧ D.blocks.totalMass=17/16 ∧
    poleTable D=[((a:ℚ)/5,1,1,0),(1/2,1,1,5/98),(1,1,-2,16/113)] ∧
    (∀ j,(D.pole j).headError=0) := by
  dsimp only
  refine ⟨?_,?_,?_,fun j=>rfl⟩
  · change altGeom _ _=altGeom _ _
    congr 1
    interval_cases a <;> decide +kernel +revert
  · change (armRationalCarrier _ _ _).blocks.totalMass=_
    rw [descriptor_mass]
    interval_cases a <;> decide +kernel +revert
  · interval_cases a <;> decide +kernel +revert

#print axioms row6_base_shape
#print axioms row10_base_shape
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
