module
public import CatalanCore.Uniform.Root.ClassDRow11
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
import all CatalanCore.Uniform.Content.Machine.OrderOneReduction
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity
-- C-NO-M01: numeric certificate only; named measure application is a separate root module.

def classDRow11A1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3909033380869262926849]).headD 0) ((raw_ints% [1080070417167162220800]).headD 0), [], [], [], []⟩

def classDRow11A1Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-388068829711]).headD 0) ((raw_ints% [47719388640]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_unit1_kernel :
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow11Design 1)) = some classDRow11A1Unit1KernelValue := by
  decide +kernel

#print axioms classDRow11A1Unit1KernelValue
#print axioms classDRow11A1_unit1_kernel

def classDRow11A1Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-73097454305]).headD 0) ((raw_ints% [35563285758]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_unit3_kernel :
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow11Design 1)) = some classDRow11A1Unit3KernelValue := by
  decide +kernel

#print axioms classDRow11A1Unit3KernelValue
#print axioms classDRow11A1_unit3_kernel

def classDRow11A1Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3287369793641]).headD 0) ((raw_ints% [1103679151680]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_unit5_kernel :
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) 5).integrateSparse
      (translatedWindow (classDRow11Design 1)) = some classDRow11A1Unit5KernelValue := by
  decide +kernel

#print axioms classDRow11A1Unit5KernelValue
#print axioms classDRow11A1_unit5_kernel

def classDRow11A1Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1651149085561]).headD 0) ((raw_ints% [691108387200]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_unit9_kernel :
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow11Design 1)) = some classDRow11A1Unit9KernelValue := by
  decide +kernel

#print axioms classDRow11A1Unit9KernelValue
#print axioms classDRow11A1_unit9_kernel

def classDRow11A1Unit11KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-321344007]).headD 0) ((raw_ints% [76095040]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_unit11_kernel :
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) 11).integrateSparse
      (translatedWindow (classDRow11Design 1)) = some classDRow11A1Unit11KernelValue := by
  decide +kernel

#print axioms classDRow11A1Unit11KernelValue
#print axioms classDRow11A1_unit11_kernel

def classDRow11A1Unit13KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-4034474202517]).headD 0) ((raw_ints% [2082749366880]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_unit13_kernel :
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) 13).integrateSparse
      (translatedWindow (classDRow11Design 1)) = some classDRow11A1Unit13KernelValue := by
  decide +kernel

#print axioms classDRow11A1Unit13KernelValue
#print axioms classDRow11A1_unit13_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A1_kernel :
    classIntegrateC (translatedType.conductor (classDRow11Design 1))
      (translatedType.template (classDRow11Design 1).compile)
      (translatedType.window (classDRow11Design 1)) = some classDRow11A1KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩)
    (classDRow11_covers 1 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow11A1KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow11Design 1)) (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow11Design 1)) = some classDRow11A1KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow11Design 1))=some v)
      (unitResidues (armConductor (classDRow11Design 1))) [classDRow11A1Unit1KernelValue, classDRow11A1Unit3KernelValue, classDRow11A1Unit5KernelValue, classDRow11A1Unit9KernelValue, classDRow11A1Unit11KernelValue, classDRow11A1Unit13KernelValue] := by
    rw [show unitResidues (armConductor (classDRow11Design 1)) = [1, 3, 5, 9, 11, 13] by decide +kernel]
    exact (List.Forall₂.cons classDRow11A1_unit1_kernel (List.Forall₂.cons classDRow11A1_unit3_kernel (List.Forall₂.cons classDRow11A1_unit5_kernel (List.Forall₂.cons classDRow11A1_unit9_kernel (List.Forall₂.cons classDRow11A1_unit11_kernel (List.Forall₂.cons classDRow11A1_unit13_kernel List.Forall₂.nil))))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow11Design 1))
    (orderOneSortedExpression (classDRow11Design 1) ((classDRow11Design 1).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow11Design 1)) [classDRow11A1Unit1KernelValue, classDRow11A1Unit3KernelValue, classDRow11A1Unit5KernelValue, classDRow11A1Unit9KernelValue, classDRow11A1Unit11KernelValue, classDRow11A1Unit13KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow11Design 1))).length:ℚ)⁻¹) ([classDRow11A1Unit1KernelValue, classDRow11A1Unit3KernelValue, classDRow11A1Unit5KernelValue, classDRow11A1Unit9KernelValue, classDRow11A1Unit11KernelValue, classDRow11A1Unit13KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow11A1KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow11A1KernelValue
#print axioms classDRow11A1_kernel

def classDRow11A2KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3909033380869262926849]).headD 0) ((raw_ints% [1080070417167162220800]).headD 0), [], [], [], []⟩

def classDRow11A2Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-321344007]).headD 0) ((raw_ints% [76095040]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_unit1_kernel :
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow11Design 2)) = some classDRow11A2Unit1KernelValue := by
  decide +kernel

#print axioms classDRow11A2Unit1KernelValue
#print axioms classDRow11A2_unit1_kernel

def classDRow11A2Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3287369793641]).headD 0) ((raw_ints% [1103679151680]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_unit3_kernel :
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow11Design 2)) = some classDRow11A2Unit3KernelValue := by
  decide +kernel

#print axioms classDRow11A2Unit3KernelValue
#print axioms classDRow11A2_unit3_kernel

def classDRow11A2Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-4034474202517]).headD 0) ((raw_ints% [2082749366880]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_unit5_kernel :
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) 5).integrateSparse
      (translatedWindow (classDRow11Design 2)) = some classDRow11A2Unit5KernelValue := by
  decide +kernel

#print axioms classDRow11A2Unit5KernelValue
#print axioms classDRow11A2_unit5_kernel

def classDRow11A2Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-388068829711]).headD 0) ((raw_ints% [47719388640]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_unit9_kernel :
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow11Design 2)) = some classDRow11A2Unit9KernelValue := by
  decide +kernel

#print axioms classDRow11A2Unit9KernelValue
#print axioms classDRow11A2_unit9_kernel

def classDRow11A2Unit11KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1651149085561]).headD 0) ((raw_ints% [691108387200]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_unit11_kernel :
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) 11).integrateSparse
      (translatedWindow (classDRow11Design 2)) = some classDRow11A2Unit11KernelValue := by
  decide +kernel

#print axioms classDRow11A2Unit11KernelValue
#print axioms classDRow11A2_unit11_kernel

def classDRow11A2Unit13KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-73097454305]).headD 0) ((raw_ints% [35563285758]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_unit13_kernel :
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) 13).integrateSparse
      (translatedWindow (classDRow11Design 2)) = some classDRow11A2Unit13KernelValue := by
  decide +kernel

#print axioms classDRow11A2Unit13KernelValue
#print axioms classDRow11A2_unit13_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A2_kernel :
    classIntegrateC (translatedType.conductor (classDRow11Design 2))
      (translatedType.template (classDRow11Design 2).compile)
      (translatedType.window (classDRow11Design 2)) = some classDRow11A2KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩)
    (classDRow11_covers 2 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow11A2KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow11Design 2)) (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow11Design 2)) = some classDRow11A2KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow11Design 2))=some v)
      (unitResidues (armConductor (classDRow11Design 2))) [classDRow11A2Unit1KernelValue, classDRow11A2Unit3KernelValue, classDRow11A2Unit5KernelValue, classDRow11A2Unit9KernelValue, classDRow11A2Unit11KernelValue, classDRow11A2Unit13KernelValue] := by
    rw [show unitResidues (armConductor (classDRow11Design 2)) = [1, 3, 5, 9, 11, 13] by decide +kernel]
    exact (List.Forall₂.cons classDRow11A2_unit1_kernel (List.Forall₂.cons classDRow11A2_unit3_kernel (List.Forall₂.cons classDRow11A2_unit5_kernel (List.Forall₂.cons classDRow11A2_unit9_kernel (List.Forall₂.cons classDRow11A2_unit11_kernel (List.Forall₂.cons classDRow11A2_unit13_kernel List.Forall₂.nil))))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow11Design 2))
    (orderOneSortedExpression (classDRow11Design 2) ((classDRow11Design 2).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow11Design 2)) [classDRow11A2Unit1KernelValue, classDRow11A2Unit3KernelValue, classDRow11A2Unit5KernelValue, classDRow11A2Unit9KernelValue, classDRow11A2Unit11KernelValue, classDRow11A2Unit13KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow11Design 2))).length:ℚ)⁻¹) ([classDRow11A2Unit1KernelValue, classDRow11A2Unit3KernelValue, classDRow11A2Unit5KernelValue, classDRow11A2Unit9KernelValue, classDRow11A2Unit11KernelValue, classDRow11A2Unit13KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow11A2KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow11A2KernelValue
#print axioms classDRow11A2_kernel

def classDRow11A3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3909033380869262926849]).headD 0) ((raw_ints% [1080070417167162220800]).headD 0), [], [], [], []⟩

def classDRow11A3Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3287369793641]).headD 0) ((raw_ints% [1103679151680]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_unit1_kernel :
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow11Design 3)) = some classDRow11A3Unit1KernelValue := by
  decide +kernel

#print axioms classDRow11A3Unit1KernelValue
#print axioms classDRow11A3_unit1_kernel

def classDRow11A3Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-388068829711]).headD 0) ((raw_ints% [47719388640]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_unit3_kernel :
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow11Design 3)) = some classDRow11A3Unit3KernelValue := by
  decide +kernel

#print axioms classDRow11A3Unit3KernelValue
#print axioms classDRow11A3_unit3_kernel

def classDRow11A3Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-321344007]).headD 0) ((raw_ints% [76095040]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_unit5_kernel :
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) 5).integrateSparse
      (translatedWindow (classDRow11Design 3)) = some classDRow11A3Unit5KernelValue := by
  decide +kernel

#print axioms classDRow11A3Unit5KernelValue
#print axioms classDRow11A3_unit5_kernel

def classDRow11A3Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-73097454305]).headD 0) ((raw_ints% [35563285758]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_unit9_kernel :
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow11Design 3)) = some classDRow11A3Unit9KernelValue := by
  decide +kernel

#print axioms classDRow11A3Unit9KernelValue
#print axioms classDRow11A3_unit9_kernel

def classDRow11A3Unit11KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-4034474202517]).headD 0) ((raw_ints% [2082749366880]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_unit11_kernel :
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) 11).integrateSparse
      (translatedWindow (classDRow11Design 3)) = some classDRow11A3Unit11KernelValue := by
  decide +kernel

#print axioms classDRow11A3Unit11KernelValue
#print axioms classDRow11A3_unit11_kernel

def classDRow11A3Unit13KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1651149085561]).headD 0) ((raw_ints% [691108387200]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_unit13_kernel :
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) 13).integrateSparse
      (translatedWindow (classDRow11Design 3)) = some classDRow11A3Unit13KernelValue := by
  decide +kernel

#print axioms classDRow11A3Unit13KernelValue
#print axioms classDRow11A3_unit13_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A3_kernel :
    classIntegrateC (translatedType.conductor (classDRow11Design 3))
      (translatedType.template (classDRow11Design 3).compile)
      (translatedType.window (classDRow11Design 3)) = some classDRow11A3KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩)
    (classDRow11_covers 3 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow11A3KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow11Design 3)) (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow11Design 3)) = some classDRow11A3KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow11Design 3))=some v)
      (unitResidues (armConductor (classDRow11Design 3))) [classDRow11A3Unit1KernelValue, classDRow11A3Unit3KernelValue, classDRow11A3Unit5KernelValue, classDRow11A3Unit9KernelValue, classDRow11A3Unit11KernelValue, classDRow11A3Unit13KernelValue] := by
    rw [show unitResidues (armConductor (classDRow11Design 3)) = [1, 3, 5, 9, 11, 13] by decide +kernel]
    exact (List.Forall₂.cons classDRow11A3_unit1_kernel (List.Forall₂.cons classDRow11A3_unit3_kernel (List.Forall₂.cons classDRow11A3_unit5_kernel (List.Forall₂.cons classDRow11A3_unit9_kernel (List.Forall₂.cons classDRow11A3_unit11_kernel (List.Forall₂.cons classDRow11A3_unit13_kernel List.Forall₂.nil))))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow11Design 3))
    (orderOneSortedExpression (classDRow11Design 3) ((classDRow11Design 3).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow11Design 3)) [classDRow11A3Unit1KernelValue, classDRow11A3Unit3KernelValue, classDRow11A3Unit5KernelValue, classDRow11A3Unit9KernelValue, classDRow11A3Unit11KernelValue, classDRow11A3Unit13KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow11Design 3))).length:ℚ)⁻¹) ([classDRow11A3Unit1KernelValue, classDRow11A3Unit3KernelValue, classDRow11A3Unit5KernelValue, classDRow11A3Unit9KernelValue, classDRow11A3Unit11KernelValue, classDRow11A3Unit13KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow11A3KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow11A3KernelValue
#print axioms classDRow11A3_kernel

def classDRow11A4KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3909033380869262926849]).headD 0) ((raw_ints% [1080070417167162220800]).headD 0), [], [], [], []⟩

def classDRow11A4Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1651149085561]).headD 0) ((raw_ints% [691108387200]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_unit1_kernel :
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow11Design 4)) = some classDRow11A4Unit1KernelValue := by
  decide +kernel

#print axioms classDRow11A4Unit1KernelValue
#print axioms classDRow11A4_unit1_kernel

def classDRow11A4Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-4034474202517]).headD 0) ((raw_ints% [2082749366880]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_unit3_kernel :
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow11Design 4)) = some classDRow11A4Unit3KernelValue := by
  decide +kernel

#print axioms classDRow11A4Unit3KernelValue
#print axioms classDRow11A4_unit3_kernel

def classDRow11A4Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-73097454305]).headD 0) ((raw_ints% [35563285758]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_unit5_kernel :
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) 5).integrateSparse
      (translatedWindow (classDRow11Design 4)) = some classDRow11A4Unit5KernelValue := by
  decide +kernel

#print axioms classDRow11A4Unit5KernelValue
#print axioms classDRow11A4_unit5_kernel

def classDRow11A4Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-321344007]).headD 0) ((raw_ints% [76095040]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_unit9_kernel :
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow11Design 4)) = some classDRow11A4Unit9KernelValue := by
  decide +kernel

#print axioms classDRow11A4Unit9KernelValue
#print axioms classDRow11A4_unit9_kernel

def classDRow11A4Unit11KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-388068829711]).headD 0) ((raw_ints% [47719388640]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_unit11_kernel :
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) 11).integrateSparse
      (translatedWindow (classDRow11Design 4)) = some classDRow11A4Unit11KernelValue := by
  decide +kernel

#print axioms classDRow11A4Unit11KernelValue
#print axioms classDRow11A4_unit11_kernel

def classDRow11A4Unit13KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3287369793641]).headD 0) ((raw_ints% [1103679151680]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_unit13_kernel :
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) 13).integrateSparse
      (translatedWindow (classDRow11Design 4)) = some classDRow11A4Unit13KernelValue := by
  decide +kernel

#print axioms classDRow11A4Unit13KernelValue
#print axioms classDRow11A4_unit13_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A4_kernel :
    classIntegrateC (translatedType.conductor (classDRow11Design 4))
      (translatedType.template (classDRow11Design 4).compile)
      (translatedType.window (classDRow11Design 4)) = some classDRow11A4KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩)
    (classDRow11_covers 4 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow11A4KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow11Design 4)) (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow11Design 4)) = some classDRow11A4KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow11Design 4))=some v)
      (unitResidues (armConductor (classDRow11Design 4))) [classDRow11A4Unit1KernelValue, classDRow11A4Unit3KernelValue, classDRow11A4Unit5KernelValue, classDRow11A4Unit9KernelValue, classDRow11A4Unit11KernelValue, classDRow11A4Unit13KernelValue] := by
    rw [show unitResidues (armConductor (classDRow11Design 4)) = [1, 3, 5, 9, 11, 13] by decide +kernel]
    exact (List.Forall₂.cons classDRow11A4_unit1_kernel (List.Forall₂.cons classDRow11A4_unit3_kernel (List.Forall₂.cons classDRow11A4_unit5_kernel (List.Forall₂.cons classDRow11A4_unit9_kernel (List.Forall₂.cons classDRow11A4_unit11_kernel (List.Forall₂.cons classDRow11A4_unit13_kernel List.Forall₂.nil))))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow11Design 4))
    (orderOneSortedExpression (classDRow11Design 4) ((classDRow11Design 4).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow11Design 4)) [classDRow11A4Unit1KernelValue, classDRow11A4Unit3KernelValue, classDRow11A4Unit5KernelValue, classDRow11A4Unit9KernelValue, classDRow11A4Unit11KernelValue, classDRow11A4Unit13KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow11Design 4))).length:ℚ)⁻¹) ([classDRow11A4Unit1KernelValue, classDRow11A4Unit3KernelValue, classDRow11A4Unit5KernelValue, classDRow11A4Unit9KernelValue, classDRow11A4Unit11KernelValue, classDRow11A4Unit13KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow11A4KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow11A4KernelValue
#print axioms classDRow11A4_kernel

def classDRow11A5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3909033380869262926849]).headD 0) ((raw_ints% [1080070417167162220800]).headD 0), [], [], [], []⟩

def classDRow11A5Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-73097454305]).headD 0) ((raw_ints% [35563285758]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_unit1_kernel :
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow11Design 5)) = some classDRow11A5Unit1KernelValue := by
  decide +kernel

#print axioms classDRow11A5Unit1KernelValue
#print axioms classDRow11A5_unit1_kernel

def classDRow11A5Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1651149085561]).headD 0) ((raw_ints% [691108387200]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_unit3_kernel :
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow11Design 5)) = some classDRow11A5Unit3KernelValue := by
  decide +kernel

#print axioms classDRow11A5Unit3KernelValue
#print axioms classDRow11A5_unit3_kernel

def classDRow11A5Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-388068829711]).headD 0) ((raw_ints% [47719388640]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_unit5_kernel :
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) 5).integrateSparse
      (translatedWindow (classDRow11Design 5)) = some classDRow11A5Unit5KernelValue := by
  decide +kernel

#print axioms classDRow11A5Unit5KernelValue
#print axioms classDRow11A5_unit5_kernel

def classDRow11A5Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-4034474202517]).headD 0) ((raw_ints% [2082749366880]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_unit9_kernel :
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow11Design 5)) = some classDRow11A5Unit9KernelValue := by
  decide +kernel

#print axioms classDRow11A5Unit9KernelValue
#print axioms classDRow11A5_unit9_kernel

def classDRow11A5Unit11KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3287369793641]).headD 0) ((raw_ints% [1103679151680]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_unit11_kernel :
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) 11).integrateSparse
      (translatedWindow (classDRow11Design 5)) = some classDRow11A5Unit11KernelValue := by
  decide +kernel

#print axioms classDRow11A5Unit11KernelValue
#print axioms classDRow11A5_unit11_kernel

def classDRow11A5Unit13KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-321344007]).headD 0) ((raw_ints% [76095040]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_unit13_kernel :
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) 13).integrateSparse
      (translatedWindow (classDRow11Design 5)) = some classDRow11A5Unit13KernelValue := by
  decide +kernel

#print axioms classDRow11A5Unit13KernelValue
#print axioms classDRow11A5_unit13_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A5_kernel :
    classIntegrateC (translatedType.conductor (classDRow11Design 5))
      (translatedType.template (classDRow11Design 5).compile)
      (translatedType.window (classDRow11Design 5)) = some classDRow11A5KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩)
    (classDRow11_covers 5 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow11A5KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow11Design 5)) (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow11Design 5)) = some classDRow11A5KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow11Design 5))=some v)
      (unitResidues (armConductor (classDRow11Design 5))) [classDRow11A5Unit1KernelValue, classDRow11A5Unit3KernelValue, classDRow11A5Unit5KernelValue, classDRow11A5Unit9KernelValue, classDRow11A5Unit11KernelValue, classDRow11A5Unit13KernelValue] := by
    rw [show unitResidues (armConductor (classDRow11Design 5)) = [1, 3, 5, 9, 11, 13] by decide +kernel]
    exact (List.Forall₂.cons classDRow11A5_unit1_kernel (List.Forall₂.cons classDRow11A5_unit3_kernel (List.Forall₂.cons classDRow11A5_unit5_kernel (List.Forall₂.cons classDRow11A5_unit9_kernel (List.Forall₂.cons classDRow11A5_unit11_kernel (List.Forall₂.cons classDRow11A5_unit13_kernel List.Forall₂.nil))))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow11Design 5))
    (orderOneSortedExpression (classDRow11Design 5) ((classDRow11Design 5).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow11Design 5)) [classDRow11A5Unit1KernelValue, classDRow11A5Unit3KernelValue, classDRow11A5Unit5KernelValue, classDRow11A5Unit9KernelValue, classDRow11A5Unit11KernelValue, classDRow11A5Unit13KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow11Design 5))).length:ℚ)⁻¹) ([classDRow11A5Unit1KernelValue, classDRow11A5Unit3KernelValue, classDRow11A5Unit5KernelValue, classDRow11A5Unit9KernelValue, classDRow11A5Unit11KernelValue, classDRow11A5Unit13KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow11A5KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow11A5KernelValue
#print axioms classDRow11A5_kernel

def classDRow11A6KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3909033380869262926849]).headD 0) ((raw_ints% [1080070417167162220800]).headD 0), [], [], [], []⟩

def classDRow11A6Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-4034474202517]).headD 0) ((raw_ints% [2082749366880]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_unit1_kernel :
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow11Design 6)) = some classDRow11A6Unit1KernelValue := by
  decide +kernel

#print axioms classDRow11A6Unit1KernelValue
#print axioms classDRow11A6_unit1_kernel

def classDRow11A6Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-321344007]).headD 0) ((raw_ints% [76095040]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_unit3_kernel :
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow11Design 6)) = some classDRow11A6Unit3KernelValue := by
  decide +kernel

#print axioms classDRow11A6Unit3KernelValue
#print axioms classDRow11A6_unit3_kernel

def classDRow11A6Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1651149085561]).headD 0) ((raw_ints% [691108387200]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_unit5_kernel :
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) 5).integrateSparse
      (translatedWindow (classDRow11Design 6)) = some classDRow11A6Unit5KernelValue := by
  decide +kernel

#print axioms classDRow11A6Unit5KernelValue
#print axioms classDRow11A6_unit5_kernel

def classDRow11A6Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-3287369793641]).headD 0) ((raw_ints% [1103679151680]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_unit9_kernel :
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow11Design 6)) = some classDRow11A6Unit9KernelValue := by
  decide +kernel

#print axioms classDRow11A6Unit9KernelValue
#print axioms classDRow11A6_unit9_kernel

def classDRow11A6Unit11KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-73097454305]).headD 0) ((raw_ints% [35563285758]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_unit11_kernel :
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) 11).integrateSparse
      (translatedWindow (classDRow11Design 6)) = some classDRow11A6Unit11KernelValue := by
  decide +kernel

#print axioms classDRow11A6Unit11KernelValue
#print axioms classDRow11A6_unit11_kernel

def classDRow11A6Unit13KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-388068829711]).headD 0) ((raw_ints% [47719388640]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_unit13_kernel :
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) 13).integrateSparse
      (translatedWindow (classDRow11Design 6)) = some classDRow11A6Unit13KernelValue := by
  decide +kernel

#print axioms classDRow11A6Unit13KernelValue
#print axioms classDRow11A6_unit13_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow11A6_kernel :
    classIntegrateC (translatedType.conductor (classDRow11Design 6))
      (translatedType.template (classDRow11Design 6).compile)
      (translatedType.window (classDRow11Design 6)) = some classDRow11A6KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩)
    (classDRow11_covers 6 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow11A6KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow11Design 6)) (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow11Design 6)) = some classDRow11A6KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow11Design 6))=some v)
      (unitResidues (armConductor (classDRow11Design 6))) [classDRow11A6Unit1KernelValue, classDRow11A6Unit3KernelValue, classDRow11A6Unit5KernelValue, classDRow11A6Unit9KernelValue, classDRow11A6Unit11KernelValue, classDRow11A6Unit13KernelValue] := by
    rw [show unitResidues (armConductor (classDRow11Design 6)) = [1, 3, 5, 9, 11, 13] by decide +kernel]
    exact (List.Forall₂.cons classDRow11A6_unit1_kernel (List.Forall₂.cons classDRow11A6_unit3_kernel (List.Forall₂.cons classDRow11A6_unit5_kernel (List.Forall₂.cons classDRow11A6_unit9_kernel (List.Forall₂.cons classDRow11A6_unit11_kernel (List.Forall₂.cons classDRow11A6_unit13_kernel List.Forall₂.nil))))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow11Design 6))
    (orderOneSortedExpression (classDRow11Design 6) ((classDRow11Design 6).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow11Design 6)) [classDRow11A6Unit1KernelValue, classDRow11A6Unit3KernelValue, classDRow11A6Unit5KernelValue, classDRow11A6Unit9KernelValue, classDRow11A6Unit11KernelValue, classDRow11A6Unit13KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow11Design 6))).length:ℚ)⁻¹) ([classDRow11A6Unit1KernelValue, classDRow11A6Unit3KernelValue, classDRow11A6Unit5KernelValue, classDRow11A6Unit9KernelValue, classDRow11A6Unit11KernelValue, classDRow11A6Unit13KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow11A6KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow11A6KernelValue
#print axioms classDRow11A6_kernel

end CatalanCore.Uniform.ClassD
