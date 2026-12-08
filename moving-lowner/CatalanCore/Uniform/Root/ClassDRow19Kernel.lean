module
public import CatalanCore.Uniform.Root.ClassDRow19KernelData
public import CatalanCore.Uniform.Root.ClassDRow19KernelTail
public import CatalanCore.Uniform.Root.ClassDRow19KernelLiteralEq
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand0
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand1
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand2
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand3
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand4
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand5
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand6
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand7
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand8
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand9
import all CatalanCore.Uniform.Root.ClassDRow19KernelBand10
import all CatalanCore.Uniform.Root.ClassDRow19KernelData
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedPivotNativeIntegration
import all CatalanCore.Uniform.Content.Machine.SparseCompile
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity
open GExpr.PivotDispatch

/-- Spine lengths only; the elements of the literal are never unfolded. -/
private theorem classDRow19_checked_length : classDRow19Unit1CheckedParts.length = 11 := by
  decide +kernel
private theorem classDRow19_bands_length : classDRow19Bands.length = 11 := by
  decide +kernel

private theorem classDRow19_parts_kernel :
    pivotBandParts classDRow19Literal classDRow19Bands = classDRow19Unit1CheckedParts := by
  have hCount : (pivotBandParts classDRow19Literal classDRow19Bands).length=11 := by
    rw [pivotBandParts,List.length_map]
    exact classDRow19_bands_length
  have hs : List.Forall₂ (fun p q => p=q)
      (pivotBandParts classDRow19Literal classDRow19Bands) classDRow19Unit1CheckedParts := by
    refine List.forall₂_of_length_eq_of_get (hCount.trans classDRow19_checked_length.symm) ?_
    intro i hi hj
    have hib : i<classDRow19Bands.length := by
      rw [pivotBandParts,List.length_map] at hi
      exact hi
    rw [← List.getD_eq_get (pivotBandParts classDRow19Literal classDRow19Bands) [] ⟨i,hi⟩,
      ← List.getD_eq_get classDRow19Unit1CheckedParts [] ⟨i,hj⟩]
    have hSource : (pivotBandParts classDRow19Literal classDRow19Bands).getD i [] =
        classDRow19Unit1Parts i := by
      have him : i<(classDRow19Bands.map (fun b =>
          GExpr.SparseCompile.pivotRuns true [] b.lower b.upper classDRow19Literal)).length := by
        rw [List.length_map]; exact hib
      unfold pivotBandParts classDRow19Unit1Parts
      rw [List.getD_eq_getElem _ _ him,List.getElem_map,List.getD_eq_getElem _ _ hib]
    rw [hSource]
    have hi11 : i<11 := classDRow19_checked_length ▸ hj
    interval_cases i
    · exact classDRow19_unit1_band0_kernel
    · exact classDRow19_unit1_band1_kernel
    · exact classDRow19_unit1_band2_kernel
    · exact classDRow19_unit1_band3_kernel
    · exact classDRow19_unit1_band4_kernel
    · exact classDRow19_unit1_band5_kernel
    · exact classDRow19_unit1_band6_kernel
    · exact classDRow19_unit1_band7_kernel
    · exact classDRow19_unit1_band8_kernel
    · exact classDRow19_unit1_band9_kernel
    · exact classDRow19_unit1_band10_kernel
  simpa only [List.forall₂_eq_eq_eq] using hs

private theorem classDRow19_unit1_kernel :
    classDRow19Unit1Expression.integrateSparse classDRow19X = some classDRow19KernelValue := by
  rw [classDRow19_literal_eq]
  refine integrateSparse_of_pivotBands classDRow19Literal classDRow19X
    classDRow19U classDRow19P classDRow19Tail classDRow19Bands classDRow19Unit1CheckedParts
    (by decide +kernel) (pivotBands_partition _ _ _) (by decide +kernel)
    classDRow19_parts_kernel classDRow19_tail_kernel classDRow19KernelValue ?_
  decide +kernel

theorem classDRow19_kernel :
    classIntegrateC (translatedType.conductor (classDRow19Design 1))
      (translatedType.template (classDRow19Design 1).compile)
      (translatedType.window (classDRow19Design 1)) = some classDRow19KernelValue := by
  rw [← classIntegrateSparseC_eq]
  have hX : translatedWindow (classDRow19Design 1) = classDRow19X := by decide +kernel
  change classIntegrateSparseC (armConductor (classDRow19Design 1))
    (translatedClosedTemplate (classDRow19Design 1).compile) (translatedWindow (classDRow19Design 1)) = some classDRow19KernelValue
  rw [hX]
  have hUnits : List.Forall₂ (fun u v =>
      (translatedClosedTemplate (classDRow19Design 1).compile u).integrateSparse classDRow19X=some v)
      (unitResidues (armConductor (classDRow19Design 1))) [classDRow19KernelValue] := by
    rw [show unitResidues (armConductor (classDRow19Design 1))=[1] by decide +kernel]
    apply List.Forall₂.cons _ List.Forall₂.nil
    rw [classDRow19_expression_eq]
    exact classDRow19_unit1_kernel
  have hc := classIntegrateSparseC_of_unitValues (armConductor (classDRow19Design 1))
    (translatedClosedTemplate (classDRow19Design 1).compile) classDRow19X [classDRow19KernelValue] hUnits
  have hm : (ClosedExpr.smul (((unitResidues (armConductor (classDRow19Design 1))).length:ℚ)⁻¹)
      ([classDRow19KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=
      classDRow19KernelValue := by decide +kernel
  simpa only [hm] using hc

#print axioms classDRow19_parts_kernel
#print axioms classDRow19_unit1_kernel
#print axioms classDRow19_kernel
end CatalanCore.Uniform.ClassD


