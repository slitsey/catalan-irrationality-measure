module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow10Generic.Keys
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU1G0
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU1G1
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU1G2
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU1G3
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU1G4
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU1G5
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU3G0
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU3G1
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU3G2
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU3G3
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU3G4
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU3G5
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU7G0
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU7G1
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU7G2
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU7G3
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU7G4
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU9G0
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU9G1
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU9G2
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU9G3
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU9G4
public import CatalanCore.Uniform.Root.ClassDRow10Generic.ReadsU9G5
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Read
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Frame
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Machine.SparseCompile
import all CatalanCore.Uniform.Content.Machine.SparseIntegrate
import all CatalanCore.Uniform.Content.Machine.TailEmit
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.PlaneSymbolic
open Content.Generic.UR.GuardedDensity
def R10U1Reads : List (PlaneSymSide × PlaneSymSide) := R10U1ReadsG0 ++ R10U1ReadsG1 ++ R10U1ReadsG2 ++ R10U1ReadsG3 ++ R10U1ReadsG4 ++ R10U1ReadsG5
def R10U1Table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) := R10U1KeysAll.zip R10U1Reads
theorem R10U1_table : planeGenericTable (planeCls (trigammaFifthsAffinePlane 1) 1) = some R10U1Table := by
  have h : (planeGenericKeys (planeCls (trigammaFifthsAffinePlane 1) 1)).map (planeGenericRead (planeCls (trigammaFifthsAffinePlane 1) 1)) = R10U1Reads.map some := by
    rw [R10U1_keys, planeGenericRead_eq (planeCls (trigammaFifthsAffinePlane 1) 1) _ _ _ R10U1_periods R10U1_scale R10U1_src]
    simp only [R10U1Reads, R10U1KeysAll, List.map_append, R10U1_reads_g0, R10U1_reads_g1, R10U1_reads_g2, R10U1_reads_g3, R10U1_reads_g4, R10U1_reads_g5]
  rw [planeGenericTable_of_reads (planeCls (trigammaFifthsAffinePlane 1) 1) _ h, R10U1_keys]
  rfl
def R10U3Reads : List (PlaneSymSide × PlaneSymSide) := R10U3ReadsG0 ++ R10U3ReadsG1 ++ R10U3ReadsG2 ++ R10U3ReadsG3 ++ R10U3ReadsG4 ++ R10U3ReadsG5
def R10U3Table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) := R10U3KeysAll.zip R10U3Reads
theorem R10U3_table : planeGenericTable (planeCls (trigammaFifthsAffinePlane 1) 3) = some R10U3Table := by
  have h : (planeGenericKeys (planeCls (trigammaFifthsAffinePlane 1) 3)).map (planeGenericRead (planeCls (trigammaFifthsAffinePlane 1) 3)) = R10U3Reads.map some := by
    rw [R10U3_keys, planeGenericRead_eq (planeCls (trigammaFifthsAffinePlane 1) 3) _ _ _ R10U3_periods R10U3_scale R10U3_src]
    simp only [R10U3Reads, R10U3KeysAll, List.map_append, R10U3_reads_g0, R10U3_reads_g1, R10U3_reads_g2, R10U3_reads_g3, R10U3_reads_g4, R10U3_reads_g5]
  rw [planeGenericTable_of_reads (planeCls (trigammaFifthsAffinePlane 1) 3) _ h, R10U3_keys]
  rfl
def R10U7Reads : List (PlaneSymSide × PlaneSymSide) := R10U7ReadsG0 ++ R10U7ReadsG1 ++ R10U7ReadsG2 ++ R10U7ReadsG3 ++ R10U7ReadsG4
def R10U7Table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) := R10U7KeysAll.zip R10U7Reads
theorem R10U7_table : planeGenericTable (planeCls (trigammaFifthsAffinePlane 1) 7) = some R10U7Table := by
  have h : (planeGenericKeys (planeCls (trigammaFifthsAffinePlane 1) 7)).map (planeGenericRead (planeCls (trigammaFifthsAffinePlane 1) 7)) = R10U7Reads.map some := by
    rw [R10U7_keys, planeGenericRead_eq (planeCls (trigammaFifthsAffinePlane 1) 7) _ _ _ R10U7_periods R10U7_scale R10U7_src]
    simp only [R10U7Reads, R10U7KeysAll, List.map_append, R10U7_reads_g0, R10U7_reads_g1, R10U7_reads_g2, R10U7_reads_g3, R10U7_reads_g4]
  rw [planeGenericTable_of_reads (planeCls (trigammaFifthsAffinePlane 1) 7) _ h, R10U7_keys]
  rfl
def R10U9Reads : List (PlaneSymSide × PlaneSymSide) := R10U9ReadsG0 ++ R10U9ReadsG1 ++ R10U9ReadsG2 ++ R10U9ReadsG3 ++ R10U9ReadsG4 ++ R10U9ReadsG5
def R10U9Table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) := R10U9KeysAll.zip R10U9Reads
theorem R10U9_table : planeGenericTable (planeCls (trigammaFifthsAffinePlane 1) 9) = some R10U9Table := by
  have h : (planeGenericKeys (planeCls (trigammaFifthsAffinePlane 1) 9)).map (planeGenericRead (planeCls (trigammaFifthsAffinePlane 1) 9)) = R10U9Reads.map some := by
    rw [R10U9_keys, planeGenericRead_eq (planeCls (trigammaFifthsAffinePlane 1) 9) _ _ _ R10U9_periods R10U9_scale R10U9_src]
    simp only [R10U9Reads, R10U9KeysAll, List.map_append, R10U9_reads_g0, R10U9_reads_g1, R10U9_reads_g2, R10U9_reads_g3, R10U9_reads_g4, R10U9_reads_g5]
  rw [planeGenericTable_of_reads (planeCls (trigammaFifthsAffinePlane 1) 9) _ h, R10U9_keys]
  rfl
end CatalanCore.Uniform.ClassD
