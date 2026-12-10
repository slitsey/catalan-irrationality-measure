module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.BoundaryDerivative
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology CatalanMeasure.Parametric

theorem vanishing_times_sqrt_hasDerivAt {B : ℂ → ℂ} {e v : ℂ}
    (hB : HasDerivAt B v e) (hB0 : B e = 0) :
    HasDerivAt (fun z => B z * Complex.sqrt (z-e)) 0 e := by
  have ht := hB.tendsto_slope.mul ((shifted_sqrt_tendsto_zero e).mono_left nhdsWithin_le_nhds)
  simp only [mul_zero] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    simp only [slope,hB0,zero_mul,sub_zero,vsub_eq_sub,smul_eq_mul]
    ring)

theorem coefficient_ne_zero_of_Gt {P : Parameters} (d : AlgebraicData P)
    {A B : ℂ → ℂ} {e : ℝ} (hA : AnalyticAt ℂ A (e : ℂ)) (hB : AnalyticAt ℂ B (e : ℂ))
    (hGy : d.Gy (A e) e = 0) (hGt : d.Gt (A e) e ≠ 0)
    (he : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ),
      d.G (A z + B z * Complex.sqrt (z-e)) z = 0) : B e ≠ 0 := by
  intro hB0
  have hder := hA.differentiableAt.hasDerivAt.fun_add
    (vanishing_times_sqrt_hasDerivAt hB.differentiableAt.hasDerivAt hB0)
  have hh := Gt_zero_of_differentiable_upper_root d hder
    (by simpa only [hB0,zero_mul,add_zero] using hGy) he
  apply hGt
  simpa only [hB0,zero_mul,add_zero] using hh

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
