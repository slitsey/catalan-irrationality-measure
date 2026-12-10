module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.NodeCalculus
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Bivariate

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem derivative_zero_of_upper_zero {F : ℂ → ℂ} {e : ℝ} {v : ℂ}
    (hF : HasDerivAt F v (e : ℂ))
    (hz : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), F z = 0) : v = 0 := by
  haveI := upperReal_neBot e
  have hzero : F e = 0 := tendsto_nhds_unique
    (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hz.mono (fun z hz => hz.symm)))
  have hγ : HasDerivAt (fun t : ℂ => (e : ℂ) + Complex.I * t) Complex.I 0 := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).const_add (e : ℂ)
  have hd : HasDerivAt (fun t : ℂ => F ((e : ℂ) + Complex.I * t)) (v * Complex.I) 0 := by
    simpa only [Function.comp_def] using hF.comp_of_eq 0 hγ (by simp)
  have hdR : HasDerivAt (fun t : ℝ => F ((e : ℂ) + Complex.I * (t : ℂ))) (v * Complex.I) 0 := by
    simpa only [Complex.ofReal_zero] using hd.comp_ofReal
  have hN : ∀ᶠ z : ℂ in 𝓝 (e : ℂ), 0 < z.im → F z = 0 := by
    change ∀ᶠ z in (𝓝 (e : ℂ) ⊓ 𝓟 {z : ℂ | 0 < z.im}), F z = 0 at hz
    simpa only [eventually_inf_principal, mem_setOf_eq] using hz
  have hcont : Continuous (fun t : ℝ => (e : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (e : ℂ) + Complex.I * (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (e : ℂ)) := by
    simpa only [Complex.ofReal_zero,mul_zero,add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => F ((e : ℂ) + Complex.I * (t : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : ℂ)) := by
    filter_upwards [ht.eventually hN,self_mem_nhdsWithin] with t ht hpos
    exact ht (by simpa using hpos)
  have hconst : HasDerivWithinAt (fun t : ℝ => F ((e : ℂ) + Complex.I * (t : ℂ))) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℂ)).congr_of_eventuallyEq heq (by simpa using hzero)
  have he : v * Complex.I = 0 :=
    (hdR.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hconst.derivWithin (uniqueDiffWithinAt_Ioi 0))
  exact (mul_eq_zero.mp he).resolve_right Complex.I_ne_zero

theorem Gt_zero_of_differentiable_upper_root {P : Parameters} (d : AlgebraicData P)
    {F : ℂ → ℂ} {e : ℝ} {v : ℂ} (hF : HasDerivAt F v (e : ℂ))
    (hGy : d.Gy (F e) e = 0)
    (hz : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), d.G (F z) z = 0) :
    d.Gt (F e) e = 0 := by
  have hd := hasDerivAt_bivariate ((d.contDiff_G 1).differentiable (by norm_num) (F e,(e : ℂ))) hF
  change HasDerivAt (fun z => d.G (F z) z)
    (deriv (fun u => d.G u e) (F e) * v + d.Gt (F e) e) (e : ℂ) at hd
  rw [d.G_fst_deriv,hGy,zero_mul,zero_add] at hd
  exact derivative_zero_of_upper_zero hd hz

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
