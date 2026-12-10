module
public import CatalanCore.Uniform.Root.ClassDRow11Kernel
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
open CatalanCore.Uniform.Decay.Class

theorem classDRow11_measure (a : ℕ) (ha : 1≤a) (hb : a≤6)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (trigammaSeventhsSubZeta2Arm a) (trigammaSeventhsSubZeta2CarrierData a ha hb)))
      (armOrderOneCarrier (trigammaSeventhsSubZeta2Arm a) (trigammaSeventhsSubZeta2CarrierData a ha hb)).nativeScale 2
      (37957517/10000000) (3877707/500000)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(43.937 : ℝ)) < |(hurwitzTail2 ((a:ℚ)/7) - CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p:ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow11Design a) classDRow11A1KernelValue).eval =
      (-(3909033380869262926849/1080070417167162220800) : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow11Design a) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow11A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have he : classIntegrateC (translatedType.conductor (classDRow11Design a))
      (translatedType.template (classDRow11Design a).compile)
      (translatedType.window (classDRow11Design a))=some classDRow11A1KernelValue := by
    interval_cases a
    · exact classDRow11A1_kernel
    · exact classDRow11A2_kernel
    · exact classDRow11A3_kernel
    · exact classDRow11A4_kernel
    · exact classDRow11A5_kernel
    · exact classDRow11A6_kernel
  let data := trigammaSeventhsSubZeta2CarrierData a ha hb
  refine translated_design_measure_at_named_centre (classDRow11Design a) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := 1) (by norm_num) ?_ ?_ ?_ ?_
  · exact trigammaSeventhsSubZeta2_centre a ha hb data
  · rw [hValue]
    norm_num
  · norm_num
  · rw [hValue]
    norm_num

#print axioms classDRow11_measure
end CatalanCore.Uniform.ClassD

