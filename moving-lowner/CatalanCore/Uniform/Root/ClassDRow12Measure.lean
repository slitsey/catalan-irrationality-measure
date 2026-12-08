module
public import CatalanCore.Uniform.Root.ClassDRow12Kernel
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecordCentres
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecords
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Filter Finset Content.Generic.HOL Content.Generic.UR
open CatalanCore CatalanFrames.P6
open CatalanCore.Uniform.Decay.Class

theorem classDRow12_measure (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (c5TranslatedArm a) (fourTrigammaFifthsSubPi2CarrierData a ha hb)))
      (armOrderOneCarrier (c5TranslatedArm a) (fourTrigammaFifthsSubPi2CarrierData a ha hb)).nativeScale 2
      3.6416726 7.32044) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(87.443 : ℝ)) < |(4 * hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2) - (p:ℝ)/q| := by
  obtain ⟨e, he, hValue⟩ : ∃ e : ClosedExpr, classIntegrateC (translatedType.conductor (classDRow12Design a))
      (translatedType.template (classDRow12Design a).compile)
      (translatedType.window (classDRow12Design a))=some e ∧
      (translatedType.rootValue (classDRow12Design a) e).eval = (-(120191704628462852369/33781115018851200000) : ℝ) := by
    interval_cases a
    · refine ⟨classDRow12A1KernelValue, classDRow12A1_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow12Design 1) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow12A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow12A2KernelValue, classDRow12A2_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow12Design 2) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow12A2KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow12A3KernelValue, classDRow12A3_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow12Design 3) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow12A3KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow12A4KernelValue, classDRow12A4_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow12Design 4) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow12A4KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := fourTrigammaFifthsSubPi2CarrierData a ha hb
  refine translated_design_measure_at_named_centre (classDRow12Design a) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := 1) (by norm_num) ?_ ?_ ?_ ?_
  · exact fourTrigammaFifthsSubPi2_centre a ha hb data
  all_goals (try rw [hValue]); norm_num

#print axioms classDRow12_measure
end CatalanCore.Uniform.ClassD
