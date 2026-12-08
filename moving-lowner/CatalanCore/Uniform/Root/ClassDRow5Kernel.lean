module
public import CatalanCore.Uniform.Root.ClassDRow5
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
import Mathlib.Data.List.Forall2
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

def classDRow5ThirdKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2826865389239469439]).headD 0) ((raw_ints% [911539293743453760]).headD 0), [], [], [], []⟩

def classDRow5ThirdUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1454564263746521]).headD 0) ((raw_ints% [388550423590560]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow5Third_unit1_kernel :
    (orderOneSortedExpression (classDRow5Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow5Design (1/3)))=some classDRow5ThirdUnit1KernelValue := by
  decide +kernel

#print axioms classDRow5Third_unit1_kernel

def classDRow5ThirdUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-29491092312231587]).headD 0) ((raw_ints% [11993938075571760]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow5Third_unit5_kernel :
    (orderOneSortedExpression (classDRow5Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow5Design (1/3)))=some classDRow5ThirdUnit5KernelValue := by
  decide +kernel

#print axioms classDRow5Third_unit5_kernel

theorem classDRow5Third_kernel :
    classIntegrateC (translatedType.conductor (classDRow5Design (1/3)))
      (translatedType.template ((classDRow5Design (1/3))).compile) (translatedType.window (classDRow5Design (1/3)))=some classDRow5ThirdKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow5Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ (classDRow5_covers (1/3) (Or.inl rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow5ThirdKernelValue
  change classIntegrateSparseC (armConductor (classDRow5Design (1/3))) (orderOneSortedExpression (classDRow5Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩)
    (translatedWindow (classDRow5Design (1/3)))=some classDRow5ThirdKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow5Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ u).integrateSparse
      (translatedWindow (classDRow5Design (1/3)))=some v) (unitResidues (armConductor (classDRow5Design (1/3)))) [classDRow5ThirdUnit1KernelValue, classDRow5ThirdUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow5Design (1/3))) = [1,5] by decide +kernel]
    exact .cons classDRow5Third_unit1_kernel (.cons classDRow5Third_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow5Third_kernel

def classDRow5TwoThirdsKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2826865389239469439]).headD 0) ((raw_ints% [911539293743453760]).headD 0), [], [], [], []⟩

def classDRow5TwoThirdsUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-29491092312231587]).headD 0) ((raw_ints% [11993938075571760]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow5TwoThirds_unit1_kernel :
    (orderOneSortedExpression (classDRow5Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow5Design (2/3)))=some classDRow5TwoThirdsUnit1KernelValue := by
  decide +kernel

#print axioms classDRow5TwoThirds_unit1_kernel

def classDRow5TwoThirdsUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1454564263746521]).headD 0) ((raw_ints% [388550423590560]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow5TwoThirds_unit5_kernel :
    (orderOneSortedExpression (classDRow5Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow5Design (2/3)))=some classDRow5TwoThirdsUnit5KernelValue := by
  decide +kernel

#print axioms classDRow5TwoThirds_unit5_kernel

theorem classDRow5TwoThirds_kernel :
    classIntegrateC (translatedType.conductor (classDRow5Design (2/3)))
      (translatedType.template ((classDRow5Design (2/3))).compile) (translatedType.window (classDRow5Design (2/3)))=some classDRow5TwoThirdsKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow5Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ (classDRow5_covers (2/3) (Or.inr rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow5TwoThirdsKernelValue
  change classIntegrateSparseC (armConductor (classDRow5Design (2/3))) (orderOneSortedExpression (classDRow5Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩)
    (translatedWindow (classDRow5Design (2/3)))=some classDRow5TwoThirdsKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow5Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ u).integrateSparse
      (translatedWindow (classDRow5Design (2/3)))=some v) (unitResidues (armConductor (classDRow5Design (2/3)))) [classDRow5TwoThirdsUnit1KernelValue, classDRow5TwoThirdsUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow5Design (2/3))) = [1,5] by decide +kernel]
    exact .cons classDRow5TwoThirds_unit1_kernel (.cons classDRow5TwoThirds_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow5TwoThirds_kernel

end CatalanCore.Uniform.ClassD
