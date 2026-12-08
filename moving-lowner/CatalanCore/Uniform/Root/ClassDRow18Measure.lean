module
public import CatalanCore.Uniform.Root.ClassDRow18Kernel
public import CatalanCore.Uniform.Root.ClassDRow18MeasureBase
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class
theorem classDRow18_measure
    (hDecay : HasScaledDecayD (classDPositiveFamily (plane2HigherCarrier 1))
      (plane2HigherCarrier 1).nativeScale 2
      (3.683006) (7.34852)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(149.965 : ℝ)) < |((riemannZeta 3).re + Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  apply classDRow18_measure_of_kernel classDRow18KernelValue classDRow18_kernel _ hDecay
  rw [ConstructionType.rootValue_eval]
  have hRate (p : ℕ) : translatedType.specialRate classDRow18Design p = 0 := rfl
  simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
  norm_num [classDRow18KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]


#print axioms classDRow18_measure
end CatalanCore.Uniform.ClassD

