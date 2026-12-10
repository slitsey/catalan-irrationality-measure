module
public import CatalanCore.Uniform.Root.ClassDRow14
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


def classDRow14QuarterKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-346959116550734401697]).headD 0)
    ((raw_ints% [97333773153617080080]).headD 0), [], [], [], []⟩

def classDRow14QuarterUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2782294518565139]).headD 0)
    ((raw_ints% [589237424198280]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow14Quarter_unit1_kernel :
    (orderOneSortedExpression (classDRow14Design (1/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ 1).integrateSparse
      (translatedWindow (classDRow14Design (1/4)))=some classDRow14QuarterUnit1KernelValue := by
  decide +kernel

#print axioms classDRow14Quarter_unit1_kernel


def classDRow14QuarterUnit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-689182737522846331]).headD 0)
    ((raw_ints% [286275803392991412]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow14Quarter_unit3_kernel :
    (orderOneSortedExpression (classDRow14Design (1/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ 3).integrateSparse
      (translatedWindow (classDRow14Design (1/4)))=some classDRow14QuarterUnit3KernelValue := by
  decide +kernel

#print axioms classDRow14Quarter_unit3_kernel

theorem classDRow14Quarter_kernel :
    classIntegrateC (translatedType.conductor (classDRow14Design (1/4)))
      (translatedType.template (classDRow14Design (1/4)).compile)
      (translatedType.window (classDRow14Design (1/4)))=some classDRow14QuarterKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow14Design (1/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ (classDRow14_covers (1/4) (by exact Or.inl rfl)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow14Design (1/4)))
      (orderOneSortedExpression (classDRow14Design (1/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩) (translatedWindow (classDRow14Design (1/4)))=some classDRow14QuarterKernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow14Design (1/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ u).integrateSparse (translatedWindow (classDRow14Design (1/4)))=some v)
        (unitResidues (armConductor (classDRow14Design (1/4)))) [classDRow14QuarterUnit1KernelValue,classDRow14QuarterUnit3KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow14Design (1/4)))=[1,3] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow14Quarter_unit1_kernel (List.Forall₂.cons classDRow14Quarter_unit3_kernel (List.Forall₂.nil))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow14Design (1/4)))
      (orderOneSortedExpression (classDRow14Design (1/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩) (translatedWindow (classDRow14Design (1/4))) [classDRow14QuarterUnit1KernelValue,classDRow14QuarterUnit3KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow14Design (1/4)))).length:ℚ)⁻¹)
      ([classDRow14QuarterUnit1KernelValue,classDRow14QuarterUnit3KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow14QuarterKernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow14Quarter_kernel

def classDRow14ThreeQuartersKernelValue : ClosedExpr := classDRow14QuarterKernelValue

def classDRow14ThreeQuartersUnit1KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-689182737522846331]).headD 0)
    ((raw_ints% [286275803392991412]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow14ThreeQuarters_unit1_kernel :
    (orderOneSortedExpression (classDRow14Design (3/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ 1).integrateSparse
      (translatedWindow (classDRow14Design (3/4)))=some classDRow14ThreeQuartersUnit1KernelValue := by
  decide +kernel

#print axioms classDRow14ThreeQuarters_unit1_kernel


def classDRow14ThreeQuartersUnit3KernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-2782294518565139]).headD 0)
    ((raw_ints% [589237424198280]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow14ThreeQuarters_unit3_kernel :
    (orderOneSortedExpression (classDRow14Design (3/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ 3).integrateSparse
      (translatedWindow (classDRow14Design (3/4)))=some classDRow14ThreeQuartersUnit3KernelValue := by
  decide +kernel

#print axioms classDRow14ThreeQuarters_unit3_kernel

theorem classDRow14ThreeQuarters_kernel :
    classIntegrateC (translatedType.conductor (classDRow14Design (3/4)))
      (translatedType.template (classDRow14Design (3/4)).compile)
      (translatedType.window (classDRow14Design (3/4)))=some classDRow14ThreeQuartersKernelValue := by
  apply classIntegrateC_of_orderOne_sorted (classDRow14Design (3/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ (classDRow14_covers (3/4) (by exact Or.inr rfl)) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change classIntegrateSparseC (armConductor (classDRow14Design (3/4)))
      (orderOneSortedExpression (classDRow14Design (3/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩) (translatedWindow (classDRow14Design (3/4)))=some classDRow14ThreeQuartersKernelValue
    have hUnits : List.Forall₂
        (fun u v => (orderOneSortedExpression (classDRow14Design (3/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩ u).integrateSparse (translatedWindow (classDRow14Design (3/4)))=some v)
        (unitResidues (armConductor (classDRow14Design (3/4)))) [classDRow14ThreeQuartersUnit1KernelValue,classDRow14ThreeQuartersUnit3KernelValue] := by
      have hResidues : unitResidues (armConductor (classDRow14Design (3/4)))=[1,3] := by decide +kernel
      rw [hResidues]
      exact List.Forall₂.cons classDRow14ThreeQuarters_unit1_kernel (List.Forall₂.cons classDRow14ThreeQuarters_unit3_kernel (List.Forall₂.nil))
    have h := classIntegrateSparseC_of_unitValues (armConductor (classDRow14Design (3/4)))
      (orderOneSortedExpression (classDRow14Design (3/4)) ⟨(14/213)/(1+14/213),[(1/2,(7/211)/(1+14/213)),(1,(4/27)/(1+14/213))]⟩) (translatedWindow (classDRow14Design (3/4))) [classDRow14ThreeQuartersUnit1KernelValue,classDRow14ThreeQuartersUnit3KernelValue] hUnits
    have hMean : ((ClosedExpr.smul (((unitResidues (armConductor (classDRow14Design (3/4)))).length:ℚ)⁻¹)
      ([classDRow14ThreeQuartersUnit1KernelValue,classDRow14ThreeQuartersUnit3KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids)=classDRow14ThreeQuartersKernelValue := by
      decide +kernel
    rw [hMean] at h
    exact h

#print axioms classDRow14ThreeQuarters_kernel

end CatalanCore.Uniform.ClassD
