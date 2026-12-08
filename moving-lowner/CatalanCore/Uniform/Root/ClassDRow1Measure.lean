module
public import CatalanCore.Uniform.Root.ClassDRow1Kernel
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDPureCarrier
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Filter Finset Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class
theorem classDRow1_measure
    (hDecay : HasScaledDecayD (classDPositiveFamily chi3PureCarrier) chi3PureCarrier.nativeScale 2
      (4.33677) (8.0778)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.839 : ℝ)) < |CatalanFrames.P6.chi3L2 - (p : ℝ)/q| := by
  have hValue : (translatedType.rootValue classDRow1Design classDRow1KernelValue).eval =
      (-874042258636152223/235743699218227200 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate classDRow1Design p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  refine translated_design_measure_at_named_centre classDRow1Design chi3PureCarrier_covers
    chi3PureCarrier_lattice (by decide +kernel) (by decide +kernel) classDRow1_kernel hDecay
    (c := 1) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num only [Rat.cast_one,one_mul]
    change chi3PureCarrier.centre = CatalanFrames.P6.chi3L2
    rw [chi3PureCarrier_eq]
    rfl
  all_goals norm_num [hValue]
#print axioms classDRow1_measure
end CatalanCore.Uniform.ClassD
