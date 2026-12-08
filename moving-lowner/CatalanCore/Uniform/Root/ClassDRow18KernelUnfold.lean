module
public import CatalanCore.Uniform.Root.ClassDHigherDecidable
public import CatalanCore.Uniform.Root.ClassDRow18KernelData
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Root.ClassDRow18KernelData
import all CatalanCore.Uniform.Root.ClassDRow18
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedPivotNativeIntegration
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Machine.SparseCompile
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity


theorem classDRow18_modes : classDRow18Design.canonical.modes = [⟨247/3456,[(1,425/6858)]⟩] := by
  decide +kernel
theorem classDRow18_unitLeaves : closedUnitLeaves classDRow18Design.canonical
    ⟨247/3456,[(1,425/6858)]⟩ 1 = [] := by
  decide +kernel
theorem classDRow18_entry : closedEntryPresent classDRow18Design.canonical
    ⟨247/3456,[(1,425/6858)]⟩ = true := by
  decide +kernel

theorem classDRow18_unfold : classDRow18Unit1Expression =
    .add (.add (.choose (closedAtom (armModeRankSuffix (⟨247/3456,[(1,425/6858)]⟩ : TranslatedArmMode)/128) (-1) true)
      (closedLine (closedDebit classDRow18Design.canonical ⟨247/3456,[(1,425/6858)]⟩) 0)
      ((closedPivotLeaves classDRow18Design.canonical ⟨247/3456,[(1,425/6858)]⟩ 1).foldl GExpr.max
        (closedScalar classDRow18Design.canonical ⟨247/3456,[(1,425/6858)]⟩ 1)))
      (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩
        ⟨-(armHigherDebit classDRow18Design.canonical ⟨247/3456,[(1,425/6858)]⟩ : ℚ),.constant 1⟩))
      (.choose (translatedPeriodGuard (translatedClosedStart classDRow18Design.canonical))
        closedZero closedZero) := by
  unfold classDRow18Unit1Expression
  simp only [closedDecoded,classDRow18_modes,List.map_cons,List.map_nil,List.foldl_nil,
    closedModeWithOffset,translatedClosedModeTemplate,classDRow18_unitLeaves,classDRow18_entry,
    ↓reduceIte]
end CatalanCore.Uniform.ClassD
