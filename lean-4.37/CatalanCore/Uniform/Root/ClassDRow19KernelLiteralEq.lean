module
public import CatalanCore.Uniform.Root.ClassDHigherDecidable
public import CatalanCore.Uniform.Root.ClassDRow19KernelData
public import CatalanCore.Uniform.Root.ClassDRow19HigherTerms
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
import all CatalanCore.Uniform.Root.ClassDRow19KernelData
import all CatalanCore.Uniform.Root.ClassDRow19ReadsData
import all CatalanCore.Uniform.Root.ClassDRow19HigherTerms
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprNativeRead
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity


theorem r19_debit : armHigherDebit r19DD r19MM = 991421200000 := by decide +kernel
theorem r19_modes : r19DD.modes = [r19MM] := by decide +kernel

-- The generator output equals the literal.  Its only expensive part, the 99 emitted
-- guarded terms, is the literal `r19_class_terms`; the rest is read off in the kernel.
set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow19_literal_eq : classDRow19Unit1Expression = classDRow19Literal := by
  have hD : closedDecoded (classDRow19Design 1).canonical 1 = closedModeWithOffset r19DD r19MM 1 := by
    unfold closedDecoded
    change (match r19DD.modes.map (fun M => closedModeWithOffset r19DD M 1) with
      | [] => closedZero | E :: Es => Es.foldl GExpr.min E) = _
    rw [r19_modes]
    rfl
  unfold classDRow19Unit1Expression
  rw [hD]
  unfold closedModeWithOffset translatedClosedModeTemplate closedScalar translatedCountedTemplate
  rw [r19_class_terms, r19_debit]
  decide +kernel
#print axioms classDRow19_literal_eq
end CatalanCore.Uniform.ClassD
