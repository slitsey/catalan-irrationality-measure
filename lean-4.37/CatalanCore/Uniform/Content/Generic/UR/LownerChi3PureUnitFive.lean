module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmFormula
public import CatalanCore.Uniform.Root.ClassD.Descriptors
public import CatalanMeasure.CellCert.RawInts

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace CatalanCore.Uniform.ClassD

open CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR

set_option maxRecDepth 8192 in
set_option profiler true in
set_option profiler.threshold 1 in
theorem chi3PureArmUnitFive :
    guardedAffineValue .direct
      (lownerArmClass chi3PureTranslatedArm
        (chi3PureTranslatedArm.modes.headD ⟨0, []⟩) 5).simpleTerms =
      (let pair : List ℤ := raw_ints% [-43310386270621, 10766518963200]
       Rat.divInt (pair.getD 0 0) (pair.getD 1 1)) := by
  decide +kernel

#print axioms chi3PureArmUnitFive

end CatalanCore.Uniform.ClassD
