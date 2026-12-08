module
public import CatalanCore.Uniform.Root.ClassDRow7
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

def classDRow7ThirdKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-100333587264587293]).headD 0) ((raw_ints% [29877129988151040]).headD 0), [], [], [], []⟩

def classDRow7ThirdUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1679362833431249]).headD 0) ((raw_ints% [438631122416256]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow7Third_unit1_kernel :
    (orderOneSortedExpression (classDRow7Design (1/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow7Design (1/3)))=some classDRow7ThirdUnit1KernelValue := by
  decide +kernel

#print axioms classDRow7Third_unit1_kernel

def classDRow7ThirdUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-337166325195403747]).headD 0) ((raw_ints% [116756679032642880]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow7Third_unit5_kernel :
    (orderOneSortedExpression (classDRow7Design (1/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow7Design (1/3)))=some classDRow7ThirdUnit5KernelValue := by
  decide +kernel

#print axioms classDRow7Third_unit5_kernel

theorem classDRow7Third_kernel :
    classIntegrateC (translatedType.conductor (classDRow7Design (1/3)))
      (translatedType.template ((classDRow7Design (1/3))).compile) (translatedType.window (classDRow7Design (1/3)))=some classDRow7ThirdKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow7Design (1/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ (classDRow7_covers (1/3) (Or.inl rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow7ThirdKernelValue
  change classIntegrateSparseC (armConductor (classDRow7Design (1/3))) (orderOneSortedExpression (classDRow7Design (1/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩)
    (translatedWindow (classDRow7Design (1/3)))=some classDRow7ThirdKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow7Design (1/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ u).integrateSparse
      (translatedWindow (classDRow7Design (1/3)))=some v) (unitResidues (armConductor (classDRow7Design (1/3)))) [classDRow7ThirdUnit1KernelValue, classDRow7ThirdUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow7Design (1/3))) = [1,5] by decide +kernel]
    exact .cons classDRow7Third_unit1_kernel (.cons classDRow7Third_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow7Third_kernel

def classDRow7TwoThirdsKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-100333587264587293]).headD 0) ((raw_ints% [29877129988151040]).headD 0), [], [], [], []⟩

def classDRow7TwoThirdsUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-337166325195403747]).headD 0) ((raw_ints% [116756679032642880]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow7TwoThirds_unit1_kernel :
    (orderOneSortedExpression (classDRow7Design (2/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow7Design (2/3)))=some classDRow7TwoThirdsUnit1KernelValue := by
  decide +kernel

#print axioms classDRow7TwoThirds_unit1_kernel

def classDRow7TwoThirdsUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1679362833431249]).headD 0) ((raw_ints% [438631122416256]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow7TwoThirds_unit5_kernel :
    (orderOneSortedExpression (classDRow7Design (2/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow7Design (2/3)))=some classDRow7TwoThirdsUnit5KernelValue := by
  decide +kernel

#print axioms classDRow7TwoThirds_unit5_kernel

theorem classDRow7TwoThirds_kernel :
    classIntegrateC (translatedType.conductor (classDRow7Design (2/3)))
      (translatedType.template ((classDRow7Design (2/3))).compile) (translatedType.window (classDRow7Design (2/3)))=some classDRow7TwoThirdsKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow7Design (2/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ (classDRow7_covers (2/3) (Or.inr rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow7TwoThirdsKernelValue
  change classIntegrateSparseC (armConductor (classDRow7Design (2/3))) (orderOneSortedExpression (classDRow7Design (2/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩)
    (translatedWindow (classDRow7Design (2/3)))=some classDRow7TwoThirdsKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow7Design (2/3)) ⟨(5/54)/(1+(5/54)),[(1/2,(6/119)/(1+(5/54))),(1,(36/251)/(1+(5/54)))]⟩ u).integrateSparse
      (translatedWindow (classDRow7Design (2/3)))=some v) (unitResidues (armConductor (classDRow7Design (2/3)))) [classDRow7TwoThirdsUnit1KernelValue, classDRow7TwoThirdsUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow7Design (2/3))) = [1,5] by decide +kernel]
    exact .cons classDRow7TwoThirds_unit1_kernel (.cons classDRow7TwoThirds_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow7TwoThirds_kernel

end CatalanCore.Uniform.ClassD
