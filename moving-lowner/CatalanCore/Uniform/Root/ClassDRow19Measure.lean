module
public import CatalanCore.Uniform.Root.ClassDRow19Kernel
public import CatalanCore.Uniform.Root.ClassDRow19MeasureBase
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

/-- Slope 1, with the recorded rank-normalized rate rounded down and disc exponent rounded up. -/
theorem classDRow19_measure
    (hDecay : HasScaledDecayD (classDPositiveFamily (plane3HigherCarrier 1))
      (plane3HigherCarrier 1).nativeScale 2
      (3.658698) (7.38254)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(53.661 : ℝ)) < |((riemannZeta 3).re - Real.pi ^ 4 / 30) - (p : ℝ) / q| := by
  have hv : (translatedType.rootValue (classDRow19Design 1) classDRow19KernelValue).eval =
      -(4034910125364848141203428894081446893664693123921067156944396209 /
        1145916626528697881655357420192719252107281908913847904640000000 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow19Design 1) p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow19KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have hGap : 0 < (3.658698 : ℝ) +
      (translatedType.rootValue (classDRow19Design 1) classDRow19KernelValue).eval := by
    rw [hv]; norm_num
  refine classDRow19_measure_of_kernel classDRow19KernelValue classDRow19_kernel hDecay hGap
    (by norm_num) ?_
  rw [hv, div_lt_iff₀ (by norm_num)]
  norm_num

#print axioms classDRow19_measure
end CatalanCore.Uniform.ClassD
