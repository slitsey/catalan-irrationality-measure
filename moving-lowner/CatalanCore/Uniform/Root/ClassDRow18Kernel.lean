module
public import CatalanCore.Uniform.Root.ClassDRow18KernelData
public import CatalanCore.Uniform.Root.ClassDRow18KernelTail
public import CatalanCore.Uniform.Root.ClassDRow18KernelLiteralEq
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand0
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand1
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand2
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand3
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand4
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand5
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand6
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand7
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand8
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand9
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand10
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand11
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand12
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand13
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand14
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand15
import all CatalanCore.Uniform.Root.ClassDRow18KernelBand16
import all CatalanCore.Uniform.Root.ClassDRow18KernelData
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
private theorem classDRow18_checked_length : classDRow18Unit1CheckedParts.length = 17 := by
  decide +kernel
private theorem classDRow18_bands_length : classDRow18Bands.length = 17 := by
  decide +kernel

private theorem classDRow18_parts_kernel :
    pivotBandParts classDRow18Literal classDRow18Bands = classDRow18Unit1CheckedParts := by
  have hCount : (pivotBandParts classDRow18Literal classDRow18Bands).length=17 := by
    rw [pivotBandParts,List.length_map]
    exact classDRow18_bands_length
  have hs : List.Forall₂ (fun p q => p=q)
      (pivotBandParts classDRow18Literal classDRow18Bands) classDRow18Unit1CheckedParts := by
    refine List.forall₂_of_length_eq_of_get (hCount.trans classDRow18_checked_length.symm) ?_
    intro i hi hj
    have hib : i<classDRow18Bands.length := by
      rw [pivotBandParts,List.length_map] at hi
      exact hi
    rw [← List.getD_eq_get (pivotBandParts classDRow18Literal classDRow18Bands) [] ⟨i,hi⟩,
      ← List.getD_eq_get classDRow18Unit1CheckedParts [] ⟨i,hj⟩]
    have hSource : (pivotBandParts classDRow18Literal classDRow18Bands).getD i [] =
        classDRow18Unit1Parts i := by
      have him : i<(classDRow18Bands.map (fun b =>
          GExpr.SparseCompile.pivotRuns true [] b.lower b.upper classDRow18Literal)).length := by
        rw [List.length_map]; exact hib
      unfold pivotBandParts classDRow18Unit1Parts
      rw [List.getD_eq_getElem _ _ him,List.getElem_map,List.getD_eq_getElem _ _ hib]
    rw [hSource]
    have hi11 : i<17 := classDRow18_checked_length ▸ hj
    interval_cases i
    · exact classDRow18_unit1_band0_kernel
    · exact classDRow18_unit1_band1_kernel
    · exact classDRow18_unit1_band2_kernel
    · exact classDRow18_unit1_band3_kernel
    · exact classDRow18_unit1_band4_kernel
    · exact classDRow18_unit1_band5_kernel
    · exact classDRow18_unit1_band6_kernel
    · exact classDRow18_unit1_band7_kernel
    · exact classDRow18_unit1_band8_kernel
    · exact classDRow18_unit1_band9_kernel
    · exact classDRow18_unit1_band10_kernel
    · exact classDRow18_unit1_band11_kernel
    · exact classDRow18_unit1_band12_kernel
    · exact classDRow18_unit1_band13_kernel
    · exact classDRow18_unit1_band14_kernel
    · exact classDRow18_unit1_band15_kernel
    · exact classDRow18_unit1_band16_kernel
  simpa only [List.forall₂_eq_eq_eq] using hs

private theorem classDRow18_unit1_kernel :
    classDRow18Unit1Expression.integrateSparse classDRow18X = some classDRow18KernelValue := by
  rw [classDRow18_literal_eq]
  refine integrateSparse_of_pivotBands classDRow18Literal classDRow18X
    classDRow18U classDRow18P classDRow18Tail classDRow18Bands classDRow18Unit1CheckedParts
    (by decide +kernel) (pivotBands_partition _ _ _) (by decide +kernel)
    classDRow18_parts_kernel classDRow18_tail_kernel classDRow18KernelValue ?_
  decide +kernel

theorem classDRow18_kernel :
    classIntegrateC (translatedType.conductor classDRow18Design)
      (translatedType.template classDRow18Design.compile)
      (translatedType.window classDRow18Design) = some classDRow18KernelValue := by
  rw [← classIntegrateSparseC_eq]
  have hX : translatedWindow classDRow18Design = classDRow18X := by decide +kernel
  change classIntegrateSparseC (armConductor classDRow18Design)
    (translatedClosedTemplate classDRow18Design.compile) (translatedWindow classDRow18Design) = some classDRow18KernelValue
  rw [hX]
  have hUnits : List.Forall₂ (fun u v =>
      (translatedClosedTemplate classDRow18Design.compile u).integrateSparse classDRow18X=some v)
      (unitResidues (armConductor classDRow18Design)) [classDRow18KernelValue] := by
    rw [show unitResidues (armConductor classDRow18Design)=[1] by decide +kernel]
    apply List.Forall₂.cons _ List.Forall₂.nil
    rw [classDRow18_expression_eq]
    exact classDRow18_unit1_kernel
  have hc := classIntegrateSparseC_of_unitValues (armConductor classDRow18Design)
    (translatedClosedTemplate classDRow18Design.compile) classDRow18X [classDRow18KernelValue] hUnits
  have hm : (ClosedExpr.smul (((unitResidues (armConductor classDRow18Design)).length:ℚ)⁻¹)
      ([classDRow18KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=
      classDRow18KernelValue := by decide +kernel
  simpa only [hm] using hc

#print axioms classDRow18_parts_kernel
#print axioms classDRow18_unit1_kernel
#print axioms classDRow18_kernel
end CatalanCore.Uniform.ClassD


