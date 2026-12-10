module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ShiftedPrimitive

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Bornology Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

/-- Derivative of the shifted primitive along any upper path. -/
theorem shiftedPrimitive_hasDerivAt {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4)
    {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (hd : HasDerivAt γ γ' t) (hu : 0 < (γ t).im) :
    HasDerivAt (fun s => shiftedPrimitive C k (γ s))
      (γ'*(correctedSheet P C.y k (γ t)-infinityCoefficient k/(γ t+Complex.I))).re t := by
  have hi : γ t+Complex.I ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    simp only [Complex.add_im,Complex.I_im]
    linarith
  have hg := (C.g_deriv k (γ t) hu).scomp t hd
  have hl := ((hd.add_const Complex.I).clog_real hi).const_mul (infinityCoefficient k)
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg.sub hl)
  convert hh using 1
  · funext s
    simp only [shiftedPrimitive,Function.comp_apply,Complex.reCLM_apply,Pi.sub_apply,
      Complex.sub_re,Complex.mul_re,infinityCoefficient_im,zero_mul,sub_zero,Complex.log_re]
  · simp only [Complex.reCLM_apply,smul_eq_mul]
    congr 1
    dsimp [correctedSheet]
    ring

 theorem shiftedPrimitive_continuousWithin {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4) {z : ℂ}
    (hz : 0 ≤ z.im) :
    ContinuousWithinAt (shiftedPrimitive C k) {z : ℂ | 0 ≤ z.im} z := by
  have hg := Complex.continuous_re.continuousAt.comp_continuousWithinAt (C.g_cont k z hz)
  have hn : z+Complex.I ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
    linarith
  exact hg.sub (((continuousWithinAt_id.add continuousWithinAt_const).norm.log
    (norm_ne_zero_iff.mpr hn)).const_mul (infinityCoefficient k).re)

/-- A compactified path starts at infinity and finishes at a finite closed-upper point.
Its regularized integral is the endpoint primitive minus the infinity constant. -/
theorem compactified_primitive_integral {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4)
    (γ γ' : ℝ → ℂ) (z : ℂ) (hz : 0 ≤ z.im)
    (hu : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hinfty : Tendsto γ (𝓝[>] 0) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}))
    (hend : Tendsto γ (𝓝[<] 1) (𝓝[{z : ℂ | 0 ≤ z.im}] z))
    (hint : IntervalIntegrable (fun s =>
      (γ' s*(correctedSheet P C.y k (γ s)-infinityCoefficient k/(γ s+Complex.I))).re)
      volume 0 1) :
    (∫ s in (0 : ℝ)..1,
      (γ' s*(correctedSheet P C.y k (γ s)-infinityCoefficient k/(γ s+Complex.I))).re) =
      shiftedPrimitive C k z-C.l k := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
    (fun s hs => shiftedPrimitive_hasDerivAt C k (hd s hs) (hu s hs)) hint
    ((shiftedPrimitive_limit C k).comp hinfty)
    ((shiftedPrimitive_continuousWithin C k hz).tendsto.comp hend)

#print axioms shiftedPrimitive_hasDerivAt
#print axioms shiftedPrimitive_continuousWithin
#print axioms compactified_primitive_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
