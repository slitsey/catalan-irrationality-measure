module
public import CatalanCore.Uniform.Root.ClassDRow12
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


def classDRow12A1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-120191704628462852369]).headD 0)
    ((raw_ints% [33781115018851200000]).headD 0), [], [], [], []⟩

def classDRow12A1Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-21636480233]).headD 0)
    ((raw_ints% [3678675000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A1_unit1_kernel :
    (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow12Design 1))=some classDRow12A1Unit1KernelValue := by
  decide +kernel

#print axioms classDRow12A1_unit1_kernel


def classDRow12A1Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-379819874209]).headD 0)
    ((raw_ints% [120615264000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A1_unit3_kernel :
    (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow12Design 1))=some classDRow12A1Unit3KernelValue := by
  decide +kernel

#print axioms classDRow12A1_unit3_kernel

def classDRow12A1Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-6348220811]).headD 0)
    ((raw_ints% [2307532500]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A1_unit7_kernel :
    (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow12Design 1))=some classDRow12A1Unit7KernelValue := by
  decide +kernel

#print axioms classDRow12A1_unit7_kernel

def classDRow12A1Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-22266354946133]).headD 0)
    ((raw_ints% [9087863400000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A1_unit9_kernel :
    (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow12Design 1))=some classDRow12A1Unit9KernelValue := by
  decide +kernel

#print axioms classDRow12A1_unit9_kernel

theorem classDRow12A1_kernel :
    classIntegrateC (translatedType.conductor (classDRow12Design 1))
      (translatedType.template (classDRow12Design 1).compile)
      (translatedType.window (classDRow12Design 1))=some classDRow12A1KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow12_covers 1 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow12Design 1))
      (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 1))=some classDRow12A1KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow12Design 1))=some v)
        (unitResidues (armConductor (classDRow12Design 1))) [classDRow12A1Unit1KernelValue,classDRow12A1Unit3KernelValue,classDRow12A1Unit7KernelValue,classDRow12A1Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow12Design 1))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow12A1_unit1_kernel (List.Forall₂.cons classDRow12A1_unit3_kernel (List.Forall₂.cons classDRow12A1_unit7_kernel (List.Forall₂.cons classDRow12A1_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow12Design 1))
      (orderOneSortedExpression (classDRow12Design 1) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 1)) [classDRow12A1Unit1KernelValue,classDRow12A1Unit3KernelValue,classDRow12A1Unit7KernelValue,classDRow12A1Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow12Design 1))).length:ℚ)⁻¹)
      ([classDRow12A1Unit1KernelValue,classDRow12A1Unit3KernelValue,classDRow12A1Unit7KernelValue,classDRow12A1Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow12A1KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow12A1_kernel

-- Independently checked sibling instance; original declaration bodies preserved.
def classDRow12A2KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-120191704628462852369]).headD 0)
    ((raw_ints% [33781115018851200000]).headD 0), [], [], [], []⟩

def classDRow12A2Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-379819874209]).headD 0)
    ((raw_ints% [120615264000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A2_unit1_kernel :
    (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow12Design 2))=some classDRow12A2Unit1KernelValue := by
  decide +kernel

#print axioms classDRow12A2_unit1_kernel


def classDRow12A2Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-22266354946133]).headD 0)
    ((raw_ints% [9087863400000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A2_unit3_kernel :
    (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow12Design 2))=some classDRow12A2Unit3KernelValue := by
  decide +kernel

#print axioms classDRow12A2_unit3_kernel

def classDRow12A2Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-21636480233]).headD 0)
    ((raw_ints% [3678675000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A2_unit7_kernel :
    (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow12Design 2))=some classDRow12A2Unit7KernelValue := by
  decide +kernel

#print axioms classDRow12A2_unit7_kernel

def classDRow12A2Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-6348220811]).headD 0)
    ((raw_ints% [2307532500]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A2_unit9_kernel :
    (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow12Design 2))=some classDRow12A2Unit9KernelValue := by
  decide +kernel

#print axioms classDRow12A2_unit9_kernel

theorem classDRow12A2_kernel :
    classIntegrateC (translatedType.conductor (classDRow12Design 2))
      (translatedType.template (classDRow12Design 2).compile)
      (translatedType.window (classDRow12Design 2))=some classDRow12A2KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow12_covers 2 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow12Design 2))
      (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 2))=some classDRow12A2KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow12Design 2))=some v)
        (unitResidues (armConductor (classDRow12Design 2))) [classDRow12A2Unit1KernelValue,classDRow12A2Unit3KernelValue,classDRow12A2Unit7KernelValue,classDRow12A2Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow12Design 2))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow12A2_unit1_kernel (List.Forall₂.cons classDRow12A2_unit3_kernel (List.Forall₂.cons classDRow12A2_unit7_kernel (List.Forall₂.cons classDRow12A2_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow12Design 2))
      (orderOneSortedExpression (classDRow12Design 2) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 2)) [classDRow12A2Unit1KernelValue,classDRow12A2Unit3KernelValue,classDRow12A2Unit7KernelValue,classDRow12A2Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow12Design 2))).length:ℚ)⁻¹)
      ([classDRow12A2Unit1KernelValue,classDRow12A2Unit3KernelValue,classDRow12A2Unit7KernelValue,classDRow12A2Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow12A2KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow12A2_kernel

-- Independently checked sibling instance; original declaration bodies preserved.
def classDRow12A3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-120191704628462852369]).headD 0)
    ((raw_ints% [33781115018851200000]).headD 0), [], [], [], []⟩

def classDRow12A3Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-6348220811]).headD 0)
    ((raw_ints% [2307532500]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A3_unit1_kernel :
    (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow12Design 3))=some classDRow12A3Unit1KernelValue := by
  decide +kernel

#print axioms classDRow12A3_unit1_kernel


def classDRow12A3Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-21636480233]).headD 0)
    ((raw_ints% [3678675000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A3_unit3_kernel :
    (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow12Design 3))=some classDRow12A3Unit3KernelValue := by
  decide +kernel

#print axioms classDRow12A3_unit3_kernel

def classDRow12A3Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-22266354946133]).headD 0)
    ((raw_ints% [9087863400000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A3_unit7_kernel :
    (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow12Design 3))=some classDRow12A3Unit7KernelValue := by
  decide +kernel

#print axioms classDRow12A3_unit7_kernel

def classDRow12A3Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-379819874209]).headD 0)
    ((raw_ints% [120615264000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A3_unit9_kernel :
    (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow12Design 3))=some classDRow12A3Unit9KernelValue := by
  decide +kernel

#print axioms classDRow12A3_unit9_kernel

theorem classDRow12A3_kernel :
    classIntegrateC (translatedType.conductor (classDRow12Design 3))
      (translatedType.template (classDRow12Design 3).compile)
      (translatedType.window (classDRow12Design 3))=some classDRow12A3KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow12_covers 3 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow12Design 3))
      (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 3))=some classDRow12A3KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow12Design 3))=some v)
        (unitResidues (armConductor (classDRow12Design 3))) [classDRow12A3Unit1KernelValue,classDRow12A3Unit3KernelValue,classDRow12A3Unit7KernelValue,classDRow12A3Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow12Design 3))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow12A3_unit1_kernel (List.Forall₂.cons classDRow12A3_unit3_kernel (List.Forall₂.cons classDRow12A3_unit7_kernel (List.Forall₂.cons classDRow12A3_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow12Design 3))
      (orderOneSortedExpression (classDRow12Design 3) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 3)) [classDRow12A3Unit1KernelValue,classDRow12A3Unit3KernelValue,classDRow12A3Unit7KernelValue,classDRow12A3Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow12Design 3))).length:ℚ)⁻¹)
      ([classDRow12A3Unit1KernelValue,classDRow12A3Unit3KernelValue,classDRow12A3Unit7KernelValue,classDRow12A3Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow12A3KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow12A3_kernel

-- Independently checked sibling instance; original declaration bodies preserved.
def classDRow12A4KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-120191704628462852369]).headD 0)
    ((raw_ints% [33781115018851200000]).headD 0), [], [], [], []⟩

def classDRow12A4Unit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-22266354946133]).headD 0)
    ((raw_ints% [9087863400000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A4_unit1_kernel :
    (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 1).integrateSparse
      (translatedWindow (classDRow12Design 4))=some classDRow12A4Unit1KernelValue := by
  decide +kernel

#print axioms classDRow12A4_unit1_kernel


def classDRow12A4Unit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-6348220811]).headD 0)
    ((raw_ints% [2307532500]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A4_unit3_kernel :
    (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 3).integrateSparse
      (translatedWindow (classDRow12Design 4))=some classDRow12A4Unit3KernelValue := by
  decide +kernel

#print axioms classDRow12A4_unit3_kernel

def classDRow12A4Unit7KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-379819874209]).headD 0)
    ((raw_ints% [120615264000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A4_unit7_kernel :
    (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 7).integrateSparse
      (translatedWindow (classDRow12Design 4))=some classDRow12A4Unit7KernelValue := by
  decide +kernel

#print axioms classDRow12A4_unit7_kernel

def classDRow12A4Unit9KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-21636480233]).headD 0)
    ((raw_ints% [3678675000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow12A4_unit9_kernel :
    (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ 9).integrateSparse
      (translatedWindow (classDRow12Design 4))=some classDRow12A4Unit9KernelValue := by
  decide +kernel

#print axioms classDRow12A4_unit9_kernel

theorem classDRow12A4_kernel :
    classIntegrateC (translatedType.conductor (classDRow12Design 4))
      (translatedType.template (classDRow12Design 4).compile)
      (translatedType.window (classDRow12Design 4))=some classDRow12A4KernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ (classDRow12_covers 4 (by decide) (by decide)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow12Design 4))
      (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 4))=some classDRow12A4KernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩ u).integrateSparse (translatedWindow (classDRow12Design 4))=some v)
        (unitResidues (armConductor (classDRow12Design 4))) [classDRow12A4Unit1KernelValue,classDRow12A4Unit3KernelValue,classDRow12A4Unit7KernelValue,classDRow12A4Unit9KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow12Design 4))=[1,3,7,9] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow12A4_unit1_kernel (List.Forall₂.cons classDRow12A4_unit3_kernel (List.Forall₂.cons classDRow12A4_unit7_kernel (List.Forall₂.cons classDRow12A4_unit9_kernel (List.Forall₂.nil))))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow12Design 4))
      (orderOneSortedExpression (classDRow12Design 4) ⟨(1/14)/(1+1/14),[(1/2,(1/25)/(1+1/14)),(1,(1/7)/(1+1/14))]⟩) (translatedWindow (classDRow12Design 4)) [classDRow12A4Unit1KernelValue,classDRow12A4Unit3KernelValue,classDRow12A4Unit7KernelValue,classDRow12A4Unit9KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow12Design 4))).length:ℚ)⁻¹)
      ([classDRow12A4Unit1KernelValue,classDRow12A4Unit3KernelValue,classDRow12A4Unit7KernelValue,classDRow12A4Unit9KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow12A4KernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow12A4_kernel

end CatalanCore.Uniform.ClassD
