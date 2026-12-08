module
public import CatalanCore.Uniform.Root.ClassDRow17Kernel
public import CatalanCore.Uniform.Root.ClassDRow17MeasureBase
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace CatalanCore.Uniform.ClassD
open Filter Content.Generic.HOL Content.Generic.UR
open CatalanCore.Uniform.Decay.Class

/-- Row 17.  The records give no certified decay pair for this arm (guide 5.654 uses the
solved `D` at the source `ρ`, "decay pending"), so `decay`, `rho`, `mu` stay parameters; only
the kernel value is fixed: the rank cap
`145897908879154757255788893341444484464646345930135405534301/46282472257906357620457029896797531608098871779871337776000`. -/
theorem classDRow17_measure {decay rho mu : ℝ}
    (hDecay : HasScaledDecayD (classDPositiveFamily zeta3HigherCarrier)
      zeta3HigherCarrier.nativeScale 2 decay rho)
    (hGap : 145897908879154757255788893341444484464646345930135405534301 /
      46282472257906357620457029896797531608098871779871337776000 < decay)
    (hRho : 0 < rho)
    (hMu : rho / (decay - 145897908879154757255788893341444484464646345930135405534301 /
      46282472257906357620457029896797531608098871779871337776000) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |(riemannZeta 3).re - (p : ℝ) / q| := by
  have hv : (translatedType.rootValue classDRow17Design classDRow17KernelValue).eval =
      -(145897908879154757255788893341444484464646345930135405534301 /
        46282472257906357620457029896797531608098871779871337776000 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate classDRow17Design p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow17KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  refine classDRow17_measure_of_kernel classDRow17KernelValue classDRow17_kernel hDecay
    (by rw [hv]; linarith) hRho ?_
  rw [hv]
  simpa only [sub_eq_add_neg] using hMu

#print axioms classDRow17_measure
end CatalanCore.Uniform.ClassD
