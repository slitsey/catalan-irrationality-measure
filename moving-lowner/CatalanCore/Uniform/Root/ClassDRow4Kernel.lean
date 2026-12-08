module
public import CatalanCore.Uniform.Root.ClassDRow4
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

def classDRow4ThirdKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-317531338191420461]).headD 0) ((raw_ints% [101282143749272640]).headD 0), [], [], [], []⟩

def classDRow4ThirdUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1359608720534761]).headD 0) ((raw_ints% [388550423590560]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow4Third_unit1_kernel :
    (orderOneSortedExpression (classDRow4Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow4Design (1/3)))=some classDRow4ThirdUnit1KernelValue := by
  decide +kernel

#print axioms classDRow4Third_unit1_kernel

def classDRow4ThirdUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2769651347665591]).headD 0) ((raw_ints% [999494839630980]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow4Third_unit5_kernel :
    (orderOneSortedExpression (classDRow4Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow4Design (1/3)))=some classDRow4ThirdUnit5KernelValue := by
  decide +kernel

#print axioms classDRow4Third_unit5_kernel

theorem classDRow4Third_kernel :
    classIntegrateC (translatedType.conductor (classDRow4Design (1/3)))
      (translatedType.template ((classDRow4Design (1/3))).compile) (translatedType.window (classDRow4Design (1/3)))=some classDRow4ThirdKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow4Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ (classDRow4_covers (1/3) (Or.inl rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow4ThirdKernelValue
  change classIntegrateSparseC (armConductor (classDRow4Design (1/3))) (orderOneSortedExpression (classDRow4Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩)
    (translatedWindow (classDRow4Design (1/3)))=some classDRow4ThirdKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow4Design (1/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ u).integrateSparse
      (translatedWindow (classDRow4Design (1/3)))=some v) (unitResidues (armConductor (classDRow4Design (1/3)))) [classDRow4ThirdUnit1KernelValue, classDRow4ThirdUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow4Design (1/3))) = [1,5] by decide +kernel]
    exact .cons classDRow4Third_unit1_kernel (.cons classDRow4Third_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow4Third_kernel


def classDRow4TwoThirdsKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-317531338191420461]).headD 0) ((raw_ints% [101282143749272640]).headD 0), [], [], [], []⟩

def classDRow4TwoThirdsUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2769651347665591]).headD 0) ((raw_ints% [999494839630980]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow4TwoThirds_unit1_kernel :
    (orderOneSortedExpression (classDRow4Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 1).integrateSparse
      (translatedWindow (classDRow4Design (2/3)))=some classDRow4TwoThirdsUnit1KernelValue := by
  decide +kernel

#print axioms classDRow4TwoThirds_unit1_kernel

def classDRow4TwoThirdsUnit5KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1359608720534761]).headD 0) ((raw_ints% [388550423590560]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow4TwoThirds_unit5_kernel :
    (orderOneSortedExpression (classDRow4Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ 5).integrateSparse
      (translatedWindow (classDRow4Design (2/3)))=some classDRow4TwoThirdsUnit5KernelValue := by
  decide +kernel

#print axioms classDRow4TwoThirds_unit5_kernel

theorem classDRow4TwoThirds_kernel :
    classIntegrateC (translatedType.conductor (classDRow4Design (2/3)))
      (translatedType.template ((classDRow4Design (2/3))).compile) (translatedType.window (classDRow4Design (2/3)))=some classDRow4TwoThirdsKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow4Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ (classDRow4_covers (2/3) (Or.inr rfl))
    (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) classDRow4TwoThirdsKernelValue
  change classIntegrateSparseC (armConductor (classDRow4Design (2/3))) (orderOneSortedExpression (classDRow4Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩)
    (translatedWindow (classDRow4Design (2/3)))=some classDRow4TwoThirdsKernelValue
  have hu : List.Forall₂ (fun u v => (orderOneSortedExpression (classDRow4Design (2/3)) ⟨(7/87)/(1+(7/87)),[(1/2,(2/63)/(1+(7/87))),(1,(15/118)/(1+(7/87)))]⟩ u).integrateSparse
      (translatedWindow (classDRow4Design (2/3)))=some v) (unitResidues (armConductor (classDRow4Design (2/3)))) [classDRow4TwoThirdsUnit1KernelValue, classDRow4TwoThirdsUnit5KernelValue] := by
    rw [show unitResidues (armConductor (classDRow4Design (2/3))) = [1,5] by decide +kernel]
    exact .cons classDRow4TwoThirds_unit1_kernel (.cons classDRow4TwoThirds_unit5_kernel .nil)
  rw [classIntegrateSparseC_of_unitValues _ _ _ _ hu]
  decide +kernel

#print axioms classDRow4TwoThirds_kernel

end CatalanCore.Uniform.ClassD
