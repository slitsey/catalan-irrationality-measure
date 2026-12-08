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
theorem chi3PureArmUnitOne :
    guardedAffineValue .direct
      (lownerArmClass chi3PureTranslatedArm
        (chi3PureTranslatedArm.modes.headD ⟨0, []⟩) 1).simpleTerms =
      (let pair : List ℤ := raw_ints% [-127553476792789, 37598676111360]
       Rat.divInt (pair.getD 0 0) (pair.getD 1 1)) := by
  decide +kernel

#print axioms chi3PureArmUnitOne

end CatalanCore.Uniform.ClassD
