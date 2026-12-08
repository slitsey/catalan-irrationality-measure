module
public import CatalanCore.Uniform.Root.ClassDHigherDecidable
public import CatalanCore.Uniform.Root.ClassDRow18KernelData
public import CatalanCore.Uniform.Root.ClassDRow18KernelPieces
public import CatalanCore.Uniform.Root.ClassDRow18KernelUnfold
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
import all CatalanCore.Uniform.Root.ClassDRow18KernelData
import all CatalanCore.Uniform.Root.ClassDRow18KernelPieces
import all CatalanCore.Uniform.Root.ClassDRow18KernelUnfold
import all CatalanCore.Uniform.Root.ClassDRow18
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedPivotNativeIntegration
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprNativeRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherImbalanceNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPolarNative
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


/-- The flat literal is the spine assembled from its pieces (no generator involved). -/
theorem classDRow18_literal_split : classDRow18Literal =
    .add (.add (.choose r18LitGuardA r18LitL (r18LitPivots.foldl GExpr.max r18LitScalar)) r18LitOff)
      r18LitGd := by
  decide +kernel

/- The scalar base: the counted base and its three leaves; the only piece that runs the Löwner
block reads. -/
set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow18_scalar_eq : closedScalar classDRow18Design.canonical
    ⟨247/3456,[(1,425/6858)]⟩ 1 = r18LitScalar := by
  decide +kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow18_pivots_eq : closedPivotLeaves classDRow18Design.canonical
    ⟨247/3456,[(1,425/6858)]⟩ 1 = r18LitPivots := by
  decide +kernel

theorem classDRow18_small_eq :
    closedAtom (armModeRankSuffix (⟨247/3456,[(1,425/6858)]⟩ : TranslatedArmMode)/128) (-1) true
        = r18LitGuardA ∧
    closedLine (closedDebit classDRow18Design.canonical ⟨247/3456,[(1,425/6858)]⟩) 0 = r18LitL ∧
    (GExpr.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩
        ⟨-(armHigherDebit classDRow18Design.canonical ⟨247/3456,[(1,425/6858)]⟩ : ℚ),.constant 1⟩)
        = r18LitOff ∧
    (GExpr.choose (translatedPeriodGuard (translatedClosedStart classDRow18Design.canonical))
        closedZero closedZero) = r18LitGd := by
  decide +kernel

theorem classDRow18_literal_eq : classDRow18Unit1Expression = classDRow18Literal := by
  obtain ⟨h1,h2,h3,h4⟩ := classDRow18_small_eq
  rw [classDRow18_unfold,classDRow18_literal_split,classDRow18_scalar_eq,classDRow18_pivots_eq,
    h1,h2,h3,h4]
#print axioms classDRow18_literal_eq
end CatalanCore.Uniform.ClassD
