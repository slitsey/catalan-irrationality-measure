module
public import CatalanCore.Uniform.Root.ClassDRow17KernelData
public import CatalanCore.Uniform.Root.ClassDRow17KernelTail
import all CatalanCore.Uniform.Root.ClassDRow17KernelBand0
import all CatalanCore.Uniform.Root.ClassDRow17KernelBand1
import all CatalanCore.Uniform.Root.ClassDRow17KernelBand2
import all CatalanCore.Uniform.Root.ClassDRow17KernelBand3
import all CatalanCore.Uniform.Root.ClassDRow17KernelBand4
import all CatalanCore.Uniform.Root.ClassDRow17KernelData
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

private theorem classDRow17_parts_kernel :
    pivotBandParts classDRow17Unit1Expression classDRow17Bands = classDRow17Unit1CheckedParts := by
  have hCount : (pivotBandParts classDRow17Unit1Expression classDRow17Bands).length=5 := by
    rw [pivotBandParts,List.length_map]
    decide +kernel
  have hs : List.Forall₂ (fun p q => p=q)
      (pivotBandParts classDRow17Unit1Expression classDRow17Bands) classDRow17Unit1CheckedParts := by
    refine List.forall₂_of_length_eq_of_get (by simpa only [classDRow17Unit1CheckedParts,List.length_cons,List.length_nil] using hCount) ?_
    intro i hi hj
    have hib : i<classDRow17Bands.length := by simpa only [pivotBandParts,List.length_map] using hi
    rw [← List.getD_eq_get (pivotBandParts classDRow17Unit1Expression classDRow17Bands) [] ⟨i,hi⟩,
      ← List.getD_eq_get classDRow17Unit1CheckedParts [] ⟨i,hj⟩]
    have hSource : (pivotBandParts classDRow17Unit1Expression classDRow17Bands).getD i [] =
        classDRow17Unit1Parts i := by
      simp only [pivotBandParts,classDRow17Unit1Parts,
        List.getD_eq_getElem (classDRow17Bands.map (fun b =>
          GExpr.SparseCompile.pivotRuns true [] b.lower b.upper classDRow17Unit1Expression)) [] hi,
        List.getD_eq_getElem classDRow17Bands ⟨0,0,()⟩ hib]
      try exact List.getElem_map _
    rw [hSource]
    have hi11 : i<5 := by simpa only [classDRow17Unit1CheckedParts,List.length_cons,List.length_nil] using hj
    interval_cases i
    · exact classDRow17_unit1_band0_kernel
    · exact classDRow17_unit1_band1_kernel
    · exact classDRow17_unit1_band2_kernel
    · exact classDRow17_unit1_band3_kernel
    · exact classDRow17_unit1_band4_kernel
  simpa only [List.forall₂_eq_eq_eq] using hs

private theorem classDRow17_unit1_kernel :
    classDRow17Unit1Expression.integrateSparse classDRow17X = some classDRow17KernelValue := by
  refine integrateSparse_of_pivotBands classDRow17Unit1Expression classDRow17X
    classDRow17U classDRow17P classDRow17Tail classDRow17Bands classDRow17Unit1CheckedParts
    (by decide +kernel) (pivotBands_partition _ _ _) (by decide +kernel)
    classDRow17_parts_kernel classDRow17_tail_kernel classDRow17KernelValue ?_
  decide +kernel

theorem classDRow17_kernel :
    classIntegrateC (translatedType.conductor classDRow17Design)
      (translatedType.template classDRow17Design.compile)
      (translatedType.window classDRow17Design) = some classDRow17KernelValue := by
  rw [← classIntegrateSparseC_eq]
  have hX : translatedWindow classDRow17Design = classDRow17X := by decide +kernel
  change classIntegrateSparseC (armConductor classDRow17Design)
    (translatedClosedTemplate classDRow17Design.compile) (translatedWindow classDRow17Design) = some classDRow17KernelValue
  rw [hX]
  have hUnits : List.Forall₂ (fun u v =>
      (translatedClosedTemplate classDRow17Design.compile u).integrateSparse classDRow17X=some v)
      (unitResidues (armConductor classDRow17Design)) [classDRow17KernelValue] := by
    rw [show unitResidues (armConductor classDRow17Design)=[1] by decide +kernel]
    apply List.Forall₂.cons _ List.Forall₂.nil
    rw [classDRow17_expression_eq]
    exact classDRow17_unit1_kernel
  have hc := classIntegrateSparseC_of_unitValues (armConductor classDRow17Design)
    (translatedClosedTemplate classDRow17Design.compile) classDRow17X [classDRow17KernelValue] hUnits
  have hm : (ClosedExpr.smul (((unitResidues (armConductor classDRow17Design)).length:ℚ)⁻¹)
      ([classDRow17KernelValue].foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids=
      classDRow17KernelValue := by decide +kernel
  simpa only [hm] using hc

#print axioms classDRow17_parts_kernel
#print axioms classDRow17_unit1_kernel
#print axioms classDRow17_kernel
end CatalanCore.Uniform.ClassD


