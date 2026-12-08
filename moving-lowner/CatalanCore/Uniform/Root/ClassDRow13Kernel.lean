module
public import CatalanCore.Uniform.Root.ClassDRow13
public import CatalanCore.Uniform.Content.Machine.OrderOneReduction
public import CatalanMeasure.CellCert.RawInts
import all CatalanCore.Uniform.Content.Machine.OrderOneReduction
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity


def classDRow13A1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1117452395660269169]).headD 0)
    ((raw_ints% [313488747374939136]).headD 0), [], [], [], []⟩

def classDRow13A1Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-58227212033]).headD 0)
    ((raw_ints% [9900050160]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A1_unit1_kernel :
    (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow13Design 1))=some classDRow13A1Unit1KernelValue := by
  decide +kernel

#print axioms classDRow13A1_unit1_kernel


def classDRow13A1Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12776678226289]).headD 0)
    ((raw_ints% [4057497480960]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A1_unit3_kernel :
    (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow13Design 1))=some classDRow13A1Unit3KernelValue := by
  decide +kernel

#print axioms classDRow13A1_unit3_kernel

def classDRow13A1Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-306670297673]).headD 0)
    ((raw_ints% [124200629280]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A1_unit7_kernel :
    (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow13Design 1))=some classDRow13A1Unit7KernelValue := by
  decide +kernel

#print axioms classDRow13A1_unit7_kernel

def classDRow13A1Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-458263842017]).headD 0)
    ((raw_ints% [166115127360]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A1_unit9_kernel :
    (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow13Design 1))=some classDRow13A1Unit9KernelValue := by
  decide +kernel

#print axioms classDRow13A1_unit9_kernel

theorem classDRow13A1_kernel :
    classIntegrateC (translatedType.conductor (classDRow13Design 1))
      (translatedType.template (classDRow13Design 1).compile)
      (translatedType.window (classDRow13Design 1))=some classDRow13A1KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow13_covers 1 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow13Design 1))
      (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 1))=some classDRow13A1KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow13Design 1))=some v)
        (unitResidues (armConductor (classDRow13Design 1))) [classDRow13A1Unit1KernelValue,classDRow13A1Unit3KernelValue,classDRow13A1Unit7KernelValue,classDRow13A1Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow13Design 1))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow13A1_unit1_kernel (List.Forall₂.cons classDRow13A1_unit3_kernel (List.Forall₂.cons classDRow13A1_unit7_kernel (List.Forall₂.cons classDRow13A1_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow13Design 1))
      (orderOneSortedExpression (classDRow13Design 1) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 1)) [classDRow13A1Unit1KernelValue,classDRow13A1Unit3KernelValue,classDRow13A1Unit7KernelValue,classDRow13A1Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow13Design 1))).length:ℚ)⁻¹)
      ([classDRow13A1Unit1KernelValue,classDRow13A1Unit3KernelValue,classDRow13A1Unit7KernelValue,classDRow13A1Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow13A1KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow13A1_kernel

-- Independently checked sibling instance; original declaration bodies preserved.
def classDRow13A2KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1117452395660269169]).headD 0)
    ((raw_ints% [313488747374939136]).headD 0), [], [], [], []⟩

def classDRow13A2Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12776678226289]).headD 0)
    ((raw_ints% [4057497480960]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A2_unit1_kernel :
    (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow13Design 2))=some classDRow13A2Unit1KernelValue := by
  decide +kernel

#print axioms classDRow13A2_unit1_kernel


def classDRow13A2Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-458263842017]).headD 0)
    ((raw_ints% [166115127360]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A2_unit3_kernel :
    (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow13Design 2))=some classDRow13A2Unit3KernelValue := by
  decide +kernel

#print axioms classDRow13A2_unit3_kernel

def classDRow13A2Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-58227212033]).headD 0)
    ((raw_ints% [9900050160]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A2_unit7_kernel :
    (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow13Design 2))=some classDRow13A2Unit7KernelValue := by
  decide +kernel

#print axioms classDRow13A2_unit7_kernel

def classDRow13A2Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-306670297673]).headD 0)
    ((raw_ints% [124200629280]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A2_unit9_kernel :
    (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow13Design 2))=some classDRow13A2Unit9KernelValue := by
  decide +kernel

#print axioms classDRow13A2_unit9_kernel

theorem classDRow13A2_kernel :
    classIntegrateC (translatedType.conductor (classDRow13Design 2))
      (translatedType.template (classDRow13Design 2).compile)
      (translatedType.window (classDRow13Design 2))=some classDRow13A2KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow13_covers 2 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow13Design 2))
      (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 2))=some classDRow13A2KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow13Design 2))=some v)
        (unitResidues (armConductor (classDRow13Design 2))) [classDRow13A2Unit1KernelValue,classDRow13A2Unit3KernelValue,classDRow13A2Unit7KernelValue,classDRow13A2Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow13Design 2))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow13A2_unit1_kernel (List.Forall₂.cons classDRow13A2_unit3_kernel (List.Forall₂.cons classDRow13A2_unit7_kernel (List.Forall₂.cons classDRow13A2_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow13Design 2))
      (orderOneSortedExpression (classDRow13Design 2) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 2)) [classDRow13A2Unit1KernelValue,classDRow13A2Unit3KernelValue,classDRow13A2Unit7KernelValue,classDRow13A2Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow13Design 2))).length:ℚ)⁻¹)
      ([classDRow13A2Unit1KernelValue,classDRow13A2Unit3KernelValue,classDRow13A2Unit7KernelValue,classDRow13A2Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow13A2KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow13A2_kernel

-- Independently checked sibling instance; original declaration bodies preserved.
def classDRow13A3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1117452395660269169]).headD 0)
    ((raw_ints% [313488747374939136]).headD 0), [], [], [], []⟩

def classDRow13A3Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-306670297673]).headD 0)
    ((raw_ints% [124200629280]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A3_unit1_kernel :
    (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow13Design 3))=some classDRow13A3Unit1KernelValue := by
  decide +kernel

#print axioms classDRow13A3_unit1_kernel


def classDRow13A3Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-58227212033]).headD 0)
    ((raw_ints% [9900050160]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A3_unit3_kernel :
    (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow13Design 3))=some classDRow13A3Unit3KernelValue := by
  decide +kernel

#print axioms classDRow13A3_unit3_kernel

def classDRow13A3Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-458263842017]).headD 0)
    ((raw_ints% [166115127360]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A3_unit7_kernel :
    (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow13Design 3))=some classDRow13A3Unit7KernelValue := by
  decide +kernel

#print axioms classDRow13A3_unit7_kernel

def classDRow13A3Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12776678226289]).headD 0)
    ((raw_ints% [4057497480960]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A3_unit9_kernel :
    (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow13Design 3))=some classDRow13A3Unit9KernelValue := by
  decide +kernel

#print axioms classDRow13A3_unit9_kernel

theorem classDRow13A3_kernel :
    classIntegrateC (translatedType.conductor (classDRow13Design 3))
      (translatedType.template (classDRow13Design 3).compile)
      (translatedType.window (classDRow13Design 3))=some classDRow13A3KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow13_covers 3 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow13Design 3))
      (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 3))=some classDRow13A3KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow13Design 3))=some v)
        (unitResidues (armConductor (classDRow13Design 3))) [classDRow13A3Unit1KernelValue,classDRow13A3Unit3KernelValue,classDRow13A3Unit7KernelValue,classDRow13A3Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow13Design 3))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow13A3_unit1_kernel (List.Forall₂.cons classDRow13A3_unit3_kernel (List.Forall₂.cons classDRow13A3_unit7_kernel (List.Forall₂.cons classDRow13A3_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow13Design 3))
      (orderOneSortedExpression (classDRow13Design 3) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 3)) [classDRow13A3Unit1KernelValue,classDRow13A3Unit3KernelValue,classDRow13A3Unit7KernelValue,classDRow13A3Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow13Design 3))).length:ℚ)⁻¹)
      ([classDRow13A3Unit1KernelValue,classDRow13A3Unit3KernelValue,classDRow13A3Unit7KernelValue,classDRow13A3Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow13A3KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow13A3_kernel

-- Independently checked sibling instance; original declaration bodies preserved.
def classDRow13A4KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-1117452395660269169]).headD 0)
    ((raw_ints% [313488747374939136]).headD 0), [], [], [], []⟩

def classDRow13A4Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-458263842017]).headD 0)
    ((raw_ints% [166115127360]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A4_unit1_kernel :
    (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow13Design 4))=some classDRow13A4Unit1KernelValue := by
  decide +kernel

#print axioms classDRow13A4_unit1_kernel


def classDRow13A4Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-306670297673]).headD 0)
    ((raw_ints% [124200629280]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A4_unit3_kernel :
    (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow13Design 4))=some classDRow13A4Unit3KernelValue := by
  decide +kernel

#print axioms classDRow13A4_unit3_kernel

def classDRow13A4Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-12776678226289]).headD 0)
    ((raw_ints% [4057497480960]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A4_unit7_kernel :
    (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow13Design 4))=some classDRow13A4Unit7KernelValue := by
  decide +kernel

#print axioms classDRow13A4_unit7_kernel

def classDRow13A4Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-58227212033]).headD 0)
    ((raw_ints% [9900050160]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow13A4_unit9_kernel :
    (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow13Design 4))=some classDRow13A4Unit9KernelValue := by
  decide +kernel

#print axioms classDRow13A4_unit9_kernel

theorem classDRow13A4_kernel :
    classIntegrateC (translatedType.conductor (classDRow13Design 4))
      (translatedType.template (classDRow13Design 4).compile)
      (translatedType.window (classDRow13Design 4))=some classDRow13A4KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow13_covers 4 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow13Design 4))
      (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 4))=some classDRow13A4KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow13Design 4))=some v)
        (unitResidues (armConductor (classDRow13Design 4))) [classDRow13A4Unit1KernelValue,classDRow13A4Unit3KernelValue,classDRow13A4Unit7KernelValue,classDRow13A4Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow13Design 4))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow13A4_unit1_kernel (List.Forall₂.cons classDRow13A4_unit3_kernel (List.Forall₂.cons classDRow13A4_unit7_kernel (List.Forall₂.cons classDRow13A4_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow13Design 4))
      (orderOneSortedExpression (classDRow13Design 4) ⟨(1/14)/(1+1/14),[(1/2,(5/116)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow13Design 4)) [classDRow13A4Unit1KernelValue,classDRow13A4Unit3KernelValue,classDRow13A4Unit7KernelValue,classDRow13A4Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow13Design 4))).length:ℚ)⁻¹)
      ([classDRow13A4Unit1KernelValue,classDRow13A4Unit3KernelValue,classDRow13A4Unit7KernelValue,classDRow13A4Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow13A4KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow13A4_kernel

end CatalanCore.Uniform.ClassD
