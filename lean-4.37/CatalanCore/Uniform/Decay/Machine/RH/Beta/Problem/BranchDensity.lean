module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.AnalyticMass
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RealBranches

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

noncomputable def complexRoot (z : ℂ) : ℂ := Complex.sqrt (z ^ 2 - 1)

theorem complexRoot_ofReal {u : ℝ} (hu : 1 < u) :
    complexRoot (u : ℂ) = (realRoot u : ℂ) := by
  have hp : 0 ≤ u ^ 2 - 1 := by nlinarith
  unfold complexRoot realRoot
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp]
  simp [Complex.sqrt, Complex.ofReal_sub, Complex.ofReal_pow, one_div]

theorem analyticAt_complexRoot {u : ℝ} (hu : 1 < u) :
    AnalyticAt ℂ complexRoot (u : ℂ) := by
  exact analyticAt_sqrt_comp ((analyticAt_id.pow 2).sub analyticAt_const)
    (Or.inl (by
      simp only [← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      nlinarith))

theorem analyticAt_analyticMass_ofReal (p : Tuple) (e : ℤ) (w : ℂ)
    {z : ℝ} (hz : z ≠ 0) : AnalyticAt ℂ (analyticMass p e w) (z : ℂ) := by
  apply analyticAt_analyticMass (by exact_mod_cast hz)
  have hp : (1 : ℝ) + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
  exact_mod_cast hp

noncomputable def branchDensity (p : Tuple) (e : ℤ) (w₁ w₂ : ℂ) (u : ℂ) : ℂ :=
  (u + complexRoot u) / complexRoot u * analyticMass p e w₁ (u + complexRoot u) +
    (u - complexRoot u) / complexRoot u * analyticMass p e w₂ (u - complexRoot u)

noncomputable def branchIntegralDensity (f g : ℂ → ℂ) (u : ℂ) : ℂ :=
  (u + complexRoot u) / complexRoot u * f (u + complexRoot u) +
    (u - complexRoot u) / complexRoot u * g (u - complexRoot u)

theorem analyticAt_branchIntegralDensity {f g : ℂ → ℂ} {u : ℝ} (hu : 1 < u)
    (hf : AnalyticAt ℂ f (outerReal u : ℂ)) (hg : AnalyticAt ℂ g (innerReal u : ℂ)) :
    AnalyticAt ℂ (branchIntegralDensity f g) (u : ℂ) := by
  have hq := analyticAt_complexRoot hu
  have ho : AnalyticAt ℂ (fun z : ℂ => z + complexRoot z) (u : ℂ) := analyticAt_id.add hq
  have hi : AnalyticAt ℂ (fun z : ℂ => z - complexRoot z) (u : ℂ) := analyticAt_id.sub hq
  have hqe : complexRoot (u : ℂ) ≠ 0 := by
    rw [complexRoot_ofReal hu]
    exact_mod_cast (realRoot_pos hu).ne'
  have hoe : (u : ℂ) + complexRoot (u : ℂ) = (outerReal u : ℂ) := by
    simp [complexRoot_ofReal hu, outerReal]
  have hie : (u : ℂ) - complexRoot (u : ℂ) = (innerReal u : ℂ) := by
    simp [complexRoot_ofReal hu, innerReal]
  exact ((ho.div hq hqe).mul (hf.comp_of_eq ho hoe)).add
    ((hi.div hq hqe).mul (hg.comp_of_eq hi hie))

theorem analyticAt_branchDensity (p : Tuple) (e : ℤ) (w₁ w₂ : ℂ)
    {u : ℝ} (hu : 1 < u) : AnalyticAt ℂ (branchDensity p e w₁ w₂) (u : ℂ) := by
  exact analyticAt_branchIntegralDensity hu
    (analyticAt_analyticMass_ofReal p e w₁ (ne_of_gt (lt_trans zero_lt_one (outerReal_gt_one hu))))
    (analyticAt_analyticMass_ofReal p e w₂ (innerReal_mem hu).1.ne')

#print axioms analyticAt_branchDensity

end CatalanCore.Uniform.Decay.Machine.RH.Beta
