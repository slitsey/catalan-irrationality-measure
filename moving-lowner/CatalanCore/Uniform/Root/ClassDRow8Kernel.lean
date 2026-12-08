module
public import CatalanCore.Uniform.Root.ClassDRow8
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

def classDRow8A1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-207040586360248453]).headD 0) ((raw_ints% [61446824210661120]).headD 0), [], [], [], []⟩

def classDRow8A1Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-31878792301]).headD 0) ((raw_ints% [5343159360]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A1_unit1_kernel :
    (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow8Design 1)) = some classDRow8A1Unit1KernelValue := by
  decide +kernel

#print axioms classDRow8A1Unit1KernelValue
#print axioms classDRow8A1_unit1_kernel

def classDRow8A1Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2918861649221]).headD 0) ((raw_ints% [913055725440]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A1_unit3_kernel :
    (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow8Design 1)) = some classDRow8A1Unit3KernelValue := by
  decide +kernel

#print axioms classDRow8A1Unit3KernelValue
#print axioms classDRow8A1_unit3_kernel

def classDRow8A1Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1927024405459]).headD 0) ((raw_ints% [823540458240]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A1_unit7_kernel :
    (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩) 7).integrateSparse
      (translatedWindow (classDRow8Design 1)) = some classDRow8A1Unit7KernelValue := by
  decide +kernel

#print axioms classDRow8A1Unit7KernelValue
#print axioms classDRow8A1_unit7_kernel

def classDRow8A1Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1880782421093]).headD 0) ((raw_ints% [952442443008]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A1_unit9_kernel :
    (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow8Design 1)) = some classDRow8A1Unit9KernelValue := by
  decide +kernel

#print axioms classDRow8A1Unit9KernelValue
#print axioms classDRow8A1_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A1_kernel :
    classIntegrateC (translatedType.conductor (classDRow8Design 1))
      (translatedType.template (classDRow8Design 1).compile)
      (translatedType.window (classDRow8Design 1)) = some classDRow8A1KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩)
    (classDRow8_covers 1 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow8A1KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow8Design 1)) (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow8Design 1)) = some classDRow8A1KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow8Design 1))=some v)
      (unitResidues (armConductor (classDRow8Design 1))) [classDRow8A1Unit1KernelValue, classDRow8A1Unit3KernelValue, classDRow8A1Unit7KernelValue, classDRow8A1Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow8Design 1)) = [1, 3, 7, 9] by decide +kernel]
    exact (List.Forall₂.cons classDRow8A1_unit1_kernel (List.Forall₂.cons classDRow8A1_unit3_kernel (List.Forall₂.cons classDRow8A1_unit7_kernel (List.Forall₂.cons classDRow8A1_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow8Design 1))
    (orderOneSortedExpression (classDRow8Design 1) ((classDRow8Design 1).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow8Design 1)) [classDRow8A1Unit1KernelValue, classDRow8A1Unit3KernelValue, classDRow8A1Unit7KernelValue, classDRow8A1Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow8Design 1))).length:ℚ)⁻¹) ([classDRow8A1Unit1KernelValue, classDRow8A1Unit3KernelValue, classDRow8A1Unit7KernelValue, classDRow8A1Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow8A1KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow8A1KernelValue
#print axioms classDRow8A1_kernel

def classDRow8A2KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-207040586360248453]).headD 0) ((raw_ints% [61446824210661120]).headD 0), [], [], [], []⟩

def classDRow8A2Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2918861649221]).headD 0) ((raw_ints% [913055725440]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A2_unit1_kernel :
    (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow8Design 2)) = some classDRow8A2Unit1KernelValue := by
  decide +kernel

#print axioms classDRow8A2Unit1KernelValue
#print axioms classDRow8A2_unit1_kernel

def classDRow8A2Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1880782421093]).headD 0) ((raw_ints% [952442443008]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A2_unit3_kernel :
    (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow8Design 2)) = some classDRow8A2Unit3KernelValue := by
  decide +kernel

#print axioms classDRow8A2Unit3KernelValue
#print axioms classDRow8A2_unit3_kernel

def classDRow8A2Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-31878792301]).headD 0) ((raw_ints% [5343159360]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A2_unit7_kernel :
    (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩) 7).integrateSparse
      (translatedWindow (classDRow8Design 2)) = some classDRow8A2Unit7KernelValue := by
  decide +kernel

#print axioms classDRow8A2Unit7KernelValue
#print axioms classDRow8A2_unit7_kernel

def classDRow8A2Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1927024405459]).headD 0) ((raw_ints% [823540458240]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A2_unit9_kernel :
    (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow8Design 2)) = some classDRow8A2Unit9KernelValue := by
  decide +kernel

#print axioms classDRow8A2Unit9KernelValue
#print axioms classDRow8A2_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A2_kernel :
    classIntegrateC (translatedType.conductor (classDRow8Design 2))
      (translatedType.template (classDRow8Design 2).compile)
      (translatedType.window (classDRow8Design 2)) = some classDRow8A2KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩)
    (classDRow8_covers 2 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow8A2KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow8Design 2)) (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow8Design 2)) = some classDRow8A2KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow8Design 2))=some v)
      (unitResidues (armConductor (classDRow8Design 2))) [classDRow8A2Unit1KernelValue, classDRow8A2Unit3KernelValue, classDRow8A2Unit7KernelValue, classDRow8A2Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow8Design 2)) = [1, 3, 7, 9] by decide +kernel]
    exact (List.Forall₂.cons classDRow8A2_unit1_kernel (List.Forall₂.cons classDRow8A2_unit3_kernel (List.Forall₂.cons classDRow8A2_unit7_kernel (List.Forall₂.cons classDRow8A2_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow8Design 2))
    (orderOneSortedExpression (classDRow8Design 2) ((classDRow8Design 2).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow8Design 2)) [classDRow8A2Unit1KernelValue, classDRow8A2Unit3KernelValue, classDRow8A2Unit7KernelValue, classDRow8A2Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow8Design 2))).length:ℚ)⁻¹) ([classDRow8A2Unit1KernelValue, classDRow8A2Unit3KernelValue, classDRow8A2Unit7KernelValue, classDRow8A2Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow8A2KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow8A2KernelValue
#print axioms classDRow8A2_kernel

def classDRow8A3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-207040586360248453]).headD 0) ((raw_ints% [61446824210661120]).headD 0), [], [], [], []⟩

def classDRow8A3Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1927024405459]).headD 0) ((raw_ints% [823540458240]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A3_unit1_kernel :
    (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow8Design 3)) = some classDRow8A3Unit1KernelValue := by
  decide +kernel

#print axioms classDRow8A3Unit1KernelValue
#print axioms classDRow8A3_unit1_kernel

def classDRow8A3Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-31878792301]).headD 0) ((raw_ints% [5343159360]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A3_unit3_kernel :
    (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow8Design 3)) = some classDRow8A3Unit3KernelValue := by
  decide +kernel

#print axioms classDRow8A3Unit3KernelValue
#print axioms classDRow8A3_unit3_kernel

def classDRow8A3Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1880782421093]).headD 0) ((raw_ints% [952442443008]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A3_unit7_kernel :
    (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩) 7).integrateSparse
      (translatedWindow (classDRow8Design 3)) = some classDRow8A3Unit7KernelValue := by
  decide +kernel

#print axioms classDRow8A3Unit7KernelValue
#print axioms classDRow8A3_unit7_kernel

def classDRow8A3Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2918861649221]).headD 0) ((raw_ints% [913055725440]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A3_unit9_kernel :
    (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow8Design 3)) = some classDRow8A3Unit9KernelValue := by
  decide +kernel

#print axioms classDRow8A3Unit9KernelValue
#print axioms classDRow8A3_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A3_kernel :
    classIntegrateC (translatedType.conductor (classDRow8Design 3))
      (translatedType.template (classDRow8Design 3).compile)
      (translatedType.window (classDRow8Design 3)) = some classDRow8A3KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩)
    (classDRow8_covers 3 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow8A3KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow8Design 3)) (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow8Design 3)) = some classDRow8A3KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow8Design 3))=some v)
      (unitResidues (armConductor (classDRow8Design 3))) [classDRow8A3Unit1KernelValue, classDRow8A3Unit3KernelValue, classDRow8A3Unit7KernelValue, classDRow8A3Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow8Design 3)) = [1, 3, 7, 9] by decide +kernel]
    exact (List.Forall₂.cons classDRow8A3_unit1_kernel (List.Forall₂.cons classDRow8A3_unit3_kernel (List.Forall₂.cons classDRow8A3_unit7_kernel (List.Forall₂.cons classDRow8A3_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow8Design 3))
    (orderOneSortedExpression (classDRow8Design 3) ((classDRow8Design 3).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow8Design 3)) [classDRow8A3Unit1KernelValue, classDRow8A3Unit3KernelValue, classDRow8A3Unit7KernelValue, classDRow8A3Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow8Design 3))).length:ℚ)⁻¹) ([classDRow8A3Unit1KernelValue, classDRow8A3Unit3KernelValue, classDRow8A3Unit7KernelValue, classDRow8A3Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow8A3KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow8A3KernelValue
#print axioms classDRow8A3_kernel

def classDRow8A4KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-207040586360248453]).headD 0) ((raw_ints% [61446824210661120]).headD 0), [], [], [], []⟩

def classDRow8A4Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1880782421093]).headD 0) ((raw_ints% [952442443008]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A4_unit1_kernel :
    (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩) 1).integrateSparse
      (translatedWindow (classDRow8Design 4)) = some classDRow8A4Unit1KernelValue := by
  decide +kernel

#print axioms classDRow8A4Unit1KernelValue
#print axioms classDRow8A4_unit1_kernel

def classDRow8A4Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1927024405459]).headD 0) ((raw_ints% [823540458240]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A4_unit3_kernel :
    (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩) 3).integrateSparse
      (translatedWindow (classDRow8Design 4)) = some classDRow8A4Unit3KernelValue := by
  decide +kernel

#print axioms classDRow8A4Unit3KernelValue
#print axioms classDRow8A4_unit3_kernel

def classDRow8A4Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2918861649221]).headD 0) ((raw_ints% [913055725440]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A4_unit7_kernel :
    (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩) 7).integrateSparse
      (translatedWindow (classDRow8Design 4)) = some classDRow8A4Unit7KernelValue := by
  decide +kernel

#print axioms classDRow8A4Unit7KernelValue
#print axioms classDRow8A4_unit7_kernel

def classDRow8A4Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-31878792301]).headD 0) ((raw_ints% [5343159360]).headD 0), [], [], [], []⟩


set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A4_unit9_kernel :
    (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩) 9).integrateSparse
      (translatedWindow (classDRow8Design 4)) = some classDRow8A4Unit9KernelValue := by
  decide +kernel

#print axioms classDRow8A4Unit9KernelValue
#print axioms classDRow8A4_unit9_kernel

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow8A4_kernel :
    classIntegrateC (translatedType.conductor (classDRow8Design 4))
      (translatedType.template (classDRow8Design 4).compile)
      (translatedType.window (classDRow8Design 4)) = some classDRow8A4KernelValue := by
  refine classIntegrateC_of_orderOne_sorted (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩)
    (classDRow8_covers 4 (by decide) (by decide))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    classDRow8A4KernelValue ?_
  change classIntegrateSparseC (armConductor (classDRow8Design 4)) (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩))
    (translatedWindow (classDRow8Design 4)) = some classDRow8A4KernelValue
  have hUnits : List.Forall₂
      (fun u v => (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩) u).integrateSparse
        (translatedWindow (classDRow8Design 4))=some v)
      (unitResidues (armConductor (classDRow8Design 4))) [classDRow8A4Unit1KernelValue, classDRow8A4Unit3KernelValue, classDRow8A4Unit7KernelValue, classDRow8A4Unit9KernelValue] := by
    rw [show unitResidues (armConductor (classDRow8Design 4)) = [1, 3, 7, 9] by decide +kernel]
    exact (List.Forall₂.cons classDRow8A4_unit1_kernel (List.Forall₂.cons classDRow8A4_unit3_kernel (List.Forall₂.cons classDRow8A4_unit7_kernel (List.Forall₂.cons classDRow8A4_unit9_kernel List.Forall₂.nil))))
  have hClass := classIntegrateSparseC_of_unitValues (armConductor (classDRow8Design 4))
    (orderOneSortedExpression (classDRow8Design 4) ((classDRow8Design 4).modes.headD ⟨0,[]⟩)) (translatedWindow (classDRow8Design 4)) [classDRow8A4Unit1KernelValue, classDRow8A4Unit3KernelValue, classDRow8A4Unit7KernelValue, classDRow8A4Unit9KernelValue] hUnits
  have hMean : (ClosedExpr.smul (((unitResidues (armConductor (classDRow8Design 4))).length:ℚ)⁻¹) ([classDRow8A4Unit1KernelValue, classDRow8A4Unit3KernelValue, classDRow8A4Unit7KernelValue, classDRow8A4Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids = classDRow8A4KernelValue := by
    decide +kernel
  simpa only [hMean] using hClass

#print axioms classDRow8A4KernelValue
#print axioms classDRow8A4_kernel

end CatalanCore.Uniform.ClassD
