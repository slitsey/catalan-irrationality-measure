module
public import CatalanCore.Uniform.Root.ClassDRow1
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
import all CatalanCore.Uniform.Content.Machine.OrderOneReduction
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

def classDRow1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-874042258636152223]).headD 0) ((raw_ints% [235743699218227200]).headD 0), [], [], [], []⟩

def classDRow1Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-127553476792789]).headD 0) ((raw_ints% [37598676111360]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow1_unit1_kernel :
    (orderOneSortedExpression classDRow1Design ⟨(27/160)/(1+(27/160)),[(1/2,(13/180)/(1+(27/160))),(1,(12/91)/(1+(27/160)))]⟩ 1).integrateSparse
      (translatedWindow classDRow1Design)=some classDRow1Unit1KernelValue := by
  decide +kernel

#print axioms classDRow1_unit1_kernel

def classDRow1Unit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-43310386270621]).headD 0) ((raw_ints% [10766518963200]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow1_unit5_kernel :
    (orderOneSortedExpression classDRow1Design ⟨(27/160)/(1+(27/160)),[(1/2,(13/180)/(1+(27/160))),(1,(12/91)/(1+(27/160)))]⟩ 5).integrateSparse
      (translatedWindow classDRow1Design)=some classDRow1Unit5KernelValue := by
  decide +kernel

#print axioms classDRow1_unit5_kernel

theorem classDRow1_kernel :
    classIntegrateC (translatedType.conductor classDRow1Design)
      (translatedType.template (classDRow1Design).compile) (translatedType.window classDRow1Design)=some classDRow1KernelValue := by
  apply classIntegrateC_of_orderOne_sorted classDRow1Design ⟨(27/160)/(1+(27/160)),[(1/2,(13/180)/(1+(27/160))),(1,(12/91)/(1+(27/160)))]⟩ classDRow1_covers
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow1KernelValue
  change classIntegrateSparseC (armConductor classDRow1Design) (orderOneSortedExpression classDRow1Design ⟨(27/160)/(1+(27/160)),[(1/2,(13/180)/(1+(27/160))),(1,(12/91)/(1+(27/160)))]⟩)
    (translatedWindow classDRow1Design)=some classDRow1KernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression classDRow1Design ⟨(27/160)/(1+(27/160)),[(1/2,(13/180)/(1+(27/160))),(1,(12/91)/(1+(27/160)))]⟩ u).integrateSparse
      (translatedWindow classDRow1Design)=some v) (unitResidues (armConductor classDRow1Design)) [classDRow1Unit1KernelValue, classDRow1Unit5KernelValue] := by
    rw [show unitResidues (armConductor classDRow1Design) = [1,5] by decide +kernel]
    exact .cons classDRow1_unit1_kernel (.cons classDRow1_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow1_kernel

end CatalanCore.Uniform.ClassD
