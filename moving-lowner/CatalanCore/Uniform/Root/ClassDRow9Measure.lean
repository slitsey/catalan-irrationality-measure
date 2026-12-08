module
public import CatalanCore.Uniform.Root.ClassDRow9Kernel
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

theorem classDRow9_measure (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (trigammaFifthsSubHalfPi2Arm a) (trigammaFifthsSubHalfPi2CarrierData a ha hb)))
      (armOrderOneCarrier (trigammaFifthsSubHalfPi2Arm a) (trigammaFifthsSubHalfPi2CarrierData a ha hb)).nativeScale 2
      (3.60668844) (7.3776036)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(414.642 : ℝ)) < |(hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2 / 2) - (p:ℝ)/q| := by
  obtain ⟨e, he, hValue⟩ : ∃ e : ClosedExpr, classIntegrateC (translatedType.conductor (classDRow9Design a))
      (translatedType.template (classDRow9Design a).compile)
      (translatedType.window (classDRow9Design a))=some e ∧
      (translatedType.rootValue (classDRow9Design a) e).eval = (-(589551607359312408885311131/164271032436699238344053760) : ℝ) := by
    interval_cases a
    · refine ⟨classDRow9A1KernelValue, classDRow9A1_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow9Design 1) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow9A1KernelValue,classDRow9A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow9A2KernelValue, classDRow9A2_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow9Design 2) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow9A2KernelValue,classDRow9A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow9A3KernelValue, classDRow9A3_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow9Design 3) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow9A3KernelValue,classDRow9A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
    · refine ⟨classDRow9A4KernelValue, classDRow9A4_kernel, ?_⟩
      rw [ConstructionType.rootValue_eval]
      have hRate (p : ℕ) : translatedType.specialRate (classDRow9Design 4) p=0 := rfl
      simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
      norm_num [classDRow9A4KernelValue,classDRow9A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := trigammaFifthsSubHalfPi2CarrierData a ha hb
  refine translated_design_measure_at_named_centre (classDRow9Design a) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := 1) (by norm_num) ?_ ?_ ?_ ?_
  · exact trigammaFifthsSubHalfPi2_centre a ha hb data
  all_goals norm_num [hValue]

#print axioms classDRow9_measure
end CatalanCore.Uniform.ClassD
