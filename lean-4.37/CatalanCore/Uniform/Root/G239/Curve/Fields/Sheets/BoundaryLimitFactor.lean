module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFactorization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem quartic_limit_factorization {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (y : Fin 4 → ℂ → ℂ)
    (hroot : ∀ k z, 0 < z.im → d.G (y k z) z=0)
    (hi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (L : Fin 4 → ℂ)
    (hL : ∀ k, Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (L k))) :
    d.GPolynomial a=C ((a : ℂ)^3*((a : ℂ)-1)^3*((a : ℂ)+1))*∏ k, (X-C (L k)) := by
  letI := upper_real_nhds_neBot a
  apply Polynomial.funext
  intro v
  change d.G v a=(C ((a : ℂ)^3*((a : ℂ)-1)^3*((a : ℂ)+1))*∏ k, (X-C (L k))).eval v
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
    Polynomial.eval_sub,Polynomial.eval_X]
  have hGC : Continuous (fun z : ℂ => d.G v z) := by
    simp_rw [← AlgebraicData.GAsTPolynomial_eval]
    fun_prop
  have hG := hGC.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ) ≤ 𝓝 (a : ℂ))
  have hA : Tendsto (fun z : ℂ => z^3*(z-1)^3*(z+1))
      (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 ((a : ℂ)^3*((a : ℂ)-1)^3*((a : ℂ)+1))) := by
    have hc : Continuous (fun z : ℂ => z^3*(z-1)^3*(z+1)) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun z : ℂ => ∏ k : Fin 4, (v-y k z))
      (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (∏ k : Fin 4, (v-L k))) := by
    apply tendsto_finsetProd
    intro k _
    exact tendsto_const_nhds.sub (hL k)
  have haw : (a : ℂ) ≠ d.w := (upper_ne_real h.w_im a).symm
  have he : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ),
      d.G v z=(z^3*(z-1)^3*(z+1))*∏ k : Fin 4, (v-y k z) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds haw).filter_mono nhdsWithin_le_nhds] with z hz hzw
    exact quartic_eval_factorization d z (fun k => y k z)
      (h.degree z (upper_ne_real hz 0) (upper_ne_real hz 1)
        (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using upper_ne_real hz (-1)))
      (hi z hz hzw) (fun k => hroot k z hz) v
  exact tendsto_nhds_unique hG ((hA.mul hprod).congr' (Filter.EventuallyEq.symm he))

#print axioms quartic_limit_factorization

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
