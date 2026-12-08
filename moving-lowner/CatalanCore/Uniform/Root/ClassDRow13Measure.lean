module
public import CatalanCore.Uniform.Root.ClassDRow13Kernel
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

theorem classDRow13_measure (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (c5bTranslatedArm a) (threeTrigammaFifthsSubSevenPi2Over6CarrierData a ha hb)))
      (armOrderOneCarrier (c5bTranslatedArm a) (threeTrigammaFifthsSubSevenPi2Over6CarrierData a ha hb)).nativeScale 2
      3.646599 7.32863) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(89.342 : ℝ)) < |(3 * hurwitzTail2 ((a : ℚ)/5) - 7 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  obtain ⟨e, he, hValue⟩ : ∃ e : ClosedExpr, classIntegrateC (translatedType.conductor (classDRow13Design a))
      (translatedType.template (classDRow13Design a).compile)
      (translatedType.window (classDRow13Design a))=some e ∧
      (translatedType.rootValue (classDRow13Design a) e).eval = (-(1117452395660269169/313488747374939136) : ℝ) := by
    interval_cases a
    · refine ⟨classDRow13A1KernelValue, classDRow13A1_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow13Design 1) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow13A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow13A2KernelValue, classDRow13A2_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow13Design 2) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow13A2KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow13A3KernelValue, classDRow13A3_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow13Design 3) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow13A3KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow13A4KernelValue, classDRow13A4_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow13Design 4) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow13A4KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := threeTrigammaFifthsSubSevenPi2Over6CarrierData a ha hb
  refine translated_design_measure_at_named_centre (classDRow13Design a) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := 1) (by norm_num) ?_ ?_ ?_ ?_
  · exact threeTrigammaFifthsSubSevenPi2Over6_centre a ha hb data
  all_goals (try rw [hValue]); norm_num

#print axioms classDRow13_measure
end CatalanCore.Uniform.ClassD
