module
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Common
public import CatalanCore.Uniform.Root.ClassDRow6Generic.Keys
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G0
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G1
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G2
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G3
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G4
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G5
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G6
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G7
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU1G8
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G0
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G1
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G2
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G3
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G4
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G5
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G6
public import CatalanCore.Uniform.Root.ClassDRow6Generic.ReadsU5G7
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
def R6U1Reads : List (PlaneSymSide × PlaneSymSide) := R6U1ReadsG0 ++ R6U1ReadsG1 ++ R6U1ReadsG2 ++ R6U1ReadsG3 ++ R6U1ReadsG4 ++ R6U1ReadsG5 ++ R6U1ReadsG6 ++ R6U1ReadsG7 ++ R6U1ReadsG8
def R6U1Table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) := R6U1KeysAll.zip R6U1Reads
theorem R6U1_table : planeGenericTable (planeCls (chiThreeAffinePlane (1/3)) 1) = some R6U1Table := by
  have h : (planeGenericKeys (planeCls (chiThreeAffinePlane (1/3)) 1)).map (planeGenericRead (planeCls (chiThreeAffinePlane (1/3)) 1)) = R6U1Reads.map some := by
    rw [R6U1_keys, planeGenericRead_eq (planeCls (chiThreeAffinePlane (1/3)) 1) _ _ _ R6U1_periods R6U1_scale R6U1_src]
    simp only [R6U1Reads, R6U1KeysAll, List.map_append, R6U1_reads_g0, R6U1_reads_g1, R6U1_reads_g2, R6U1_reads_g3, R6U1_reads_g4, R6U1_reads_g5, R6U1_reads_g6, R6U1_reads_g7, R6U1_reads_g8]
  rw [planeGenericTable_of_reads (planeCls (chiThreeAffinePlane (1/3)) 1) _ h, R6U1_keys]
  rfl
def R6U5Reads : List (PlaneSymSide × PlaneSymSide) := R6U5ReadsG0 ++ R6U5ReadsG1 ++ R6U5ReadsG2 ++ R6U5ReadsG3 ++ R6U5ReadsG4 ++ R6U5ReadsG5 ++ R6U5ReadsG6 ++ R6U5ReadsG7
def R6U5Table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) := R6U5KeysAll.zip R6U5Reads
theorem R6U5_table : planeGenericTable (planeCls (chiThreeAffinePlane (1/3)) 5) = some R6U5Table := by
  have h : (planeGenericKeys (planeCls (chiThreeAffinePlane (1/3)) 5)).map (planeGenericRead (planeCls (chiThreeAffinePlane (1/3)) 5)) = R6U5Reads.map some := by
    rw [R6U5_keys, planeGenericRead_eq (planeCls (chiThreeAffinePlane (1/3)) 5) _ _ _ R6U5_periods R6U5_scale R6U5_src]
    simp only [R6U5Reads, R6U5KeysAll, List.map_append, R6U5_reads_g0, R6U5_reads_g1, R6U5_reads_g2, R6U5_reads_g3, R6U5_reads_g4, R6U5_reads_g5, R6U5_reads_g6, R6U5_reads_g7]
  rw [planeGenericTable_of_reads (planeCls (chiThreeAffinePlane (1/3)) 5) _ h, R6U5_keys]
  rfl
end CatalanCore.Uniform.ClassD
