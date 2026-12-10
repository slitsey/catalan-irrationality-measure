module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PathRoots.Models
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ZeroLimit
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.PathMatching
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.PathRootProof
open Continuation NodePairing Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem chartPhysical_one_limit (h : ℝ) (hh : 0<h) (p : ℕ) (hp : 0<p)
    (u : ℝ → ℂ) (hu : Continuous u) :
    Tendsto (fun s : ℝ => (infinityPath 1 h p s-1)*chartPhysical 3 1 h p u s)
      (𝓝[<] 1) (𝓝 (-(AlgebraicData.b2 CatalanCore.GNV.g239):ℂ)) := by
  have hz : Tendsto (infinityPath 1 h p) (𝓝[<] 1) (𝓝 (1:ℂ)) := by
    have ht := (infinityPath_hasDerivAt 1 h p (s:=1) (by norm_num)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
    simpa only [infinityPath_one 1 h hp,Complex.ofReal_one] using ht
  have hm : Tendsto (fun s => infinityPath 1 h p s-1) (𝓝[<] (1:ℝ)) (𝓝 (0:ℂ)) := by
    simpa only [sub_self] using hz.sub_const 1
  have hr0 := hm.div hz (by norm_num : (1:ℂ)≠0)
  have hri := hm.div (hz.add tendsto_const_nhds) (by
    intro he
    have hh := congrArg Complex.im he
    norm_num at hh : (1:ℂ)+I≠0)
  have hc : Tendsto (fun _ : ℝ => -(AlgebraicData.b2 CatalanCore.GNV.g239:ℂ))
      (𝓝[<] 1) (𝓝 (-(AlgebraicData.b2 CatalanCore.GNV.g239:ℂ))) := tendsto_const_nhds
  have href : Tendsto (fun s : ℝ => (infinityPath 1 h p s-1)*Source.physicalReference 3 (infinityPath 1 h p s))
      (𝓝[<] 1) (𝓝 (-(AlgebraicData.b2 CatalanCore.GNV.g239):ℂ)) := by
    have ht := ((hr0.const_mul (-(AlgebraicData.b1 CatalanCore.GNV.g239):ℂ)).add hc).sub hri
    simp only [zero_div,mul_zero,zero_add,sub_zero] at ht
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
    let z := infinityPath 1 h p s
    have hzpos : 0<z.im := infinityPath_upper 1 hh p hs
    have h0 : z≠0 := by intro he; simpa [he] using hzpos
    have h1 : z-1≠0 := by intro he; have he' := sub_eq_zero.mp he; simpa [he'] using hzpos
    have hi : z+I≠0 := by
      intro he
      have him := congrArg Complex.im he
      simp only [add_im,I_im,zero_im] at him
      linarith
    change (-(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)*((z-1)/z)-
      (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)-(z-1)/(z+I))=(z-1)*Source.physicalReference 3 z
    simp [Source.physicalReference]
    field_simp [h0,h1,hi] <;> ring
  have hs : Tendsto (fun s : ℝ => (s:ℂ)^(2*p)*u s) (𝓝[<] 1) (𝓝 ((1:ℂ)^(2*p)*u 1)) :=
    (((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).pow _).mul
      ((hu.tendsto 1).mono_left nhdsWithin_le_nhds)
  have ht := href.add (hm.mul hs)
  simpa only [chartPhysical,mul_add,mul_assoc,zero_mul,add_zero] using ht

theorem family_w_re_gt_minus_one (t : NodeParameter) : -1<(familyData t).w.re := by
  have hh := familyCoordinate_bound t 4
  change |(familyData t).w.re-(unitCentre[6]!:ℝ)/(unitScale:ℝ)|≤boxRadius 4 at hh
  have h := (abs_le.mp hh).1
  norm_num [boxRadius,unitCentre,unitScale,familyDelta] at h
  linarith

theorem rate_path_ne_node (t : NodeParameter) (i : Fin 9) (s : ℝ) :
    infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s≠(familyData t).w := by
  intro he
  have hh := congrArg Complex.re he
  rw [NodePairing.infinityPath_re] at hh
  have hn := NodePairing.family_w_re_negative t
  have hp := family_w_re_gt_minus_one t
  fin_cases i <;> norm_num [ratePathAnchor] at hh <;> linarith
#print axioms chartPhysical_one_limit
#print axioms rate_path_ne_node
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.PathRootProof
