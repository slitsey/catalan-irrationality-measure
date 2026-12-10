module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.InfinityLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open Set Filter Topology Complex

theorem chartPhysical_zero_limit (h : ℝ) (hh : 0<h) (p : ℕ) (hp : 0<p)
    (u : ℝ → ℂ) (hu : Continuous u) :
    Tendsto (fun s : ℝ => infinityPath 0 h p s*chartPhysical 3 0 h p u s)
      (𝓝[<] 1) (𝓝 (-(AlgebraicData.b1 CatalanCore.GNV.g239):ℂ)) := by
  have hz : Tendsto (infinityPath 0 h p) (𝓝[<] 1) (𝓝 (0:ℂ)) := by
    have ht := (infinityPath_hasDerivAt 0 h p (s:=1) (by norm_num)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
    simpa only [infinityPath_one 0 h hp,Complex.ofReal_zero] using ht
  have hri := hz.div (hz.add tendsto_const_nhds) (by simp : (0:ℂ)+Complex.I≠0)
  have hrm := hz.div (hz.sub tendsto_const_nhds) (by norm_num : (0:ℂ)-1≠0)
  have href : Tendsto (fun s : ℝ => infinityPath 0 h p s*Source.physicalReference 3 (infinityPath 0 h p s))
      (𝓝[<] 1) (𝓝 (-(AlgebraicData.b1 CatalanCore.GNV.g239):ℂ)) := by
    have hconst : Tendsto (fun _ : ℝ => -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))
        (𝓝[<] 1) (𝓝 (-(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))) := tendsto_const_nhds
    have ht := (hconst.sub (hrm.const_mul (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ))).sub hri
    simp only [zero_div,mul_zero,sub_zero] at ht
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
    have hzim := infinityPath_upper 0 hh p hs
    have h0 : infinityPath 0 h p s≠0 := by intro he; simpa [he] using hzim
    have h1 : infinityPath 0 h p s-1≠0 := by intro he; have he' := sub_eq_zero.mp he; simpa [he'] using hzim
    have hi : infinityPath 0 h p s+Complex.I≠0 := by
      intro he
      have he' := congrArg Complex.im he
      simp only [add_im,I_im,zero_im] at he'
      linarith
    simpa [Pi.div_apply] using (weighted_reference 3 _ h0 h1 hi).symm
  have hs : Tendsto (fun s : ℝ => (s:ℂ)^(2*p)*u s) (𝓝[<] 1) (𝓝 ((1:ℂ)^(2*p)*u 1)) :=
    (((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).pow _).mul
      ((hu.tendsto 1).mono_left nhdsWithin_le_nhds)
  have ht := href.add (hz.mul hs)
  simpa only [chartPhysical,mul_add,mul_assoc,zero_mul,add_zero] using ht

#print axioms chartPhysical_zero_limit
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
