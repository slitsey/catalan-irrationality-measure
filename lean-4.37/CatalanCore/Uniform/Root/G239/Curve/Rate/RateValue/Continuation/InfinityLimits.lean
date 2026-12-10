module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.PhysicalChart
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Set Filter Topology Complex

noncomputable def pathNumerator (a h : ℝ) (p : ℕ) (s : ℝ) : ℂ :=
  (a:ℂ)*(s:ℂ)^p+Complex.I*(h:ℂ)*(1-(s:ℂ))^p

theorem infinityPath_numerator (a h : ℝ) (p : ℕ) (s : ℝ) (hs : s≠0) :
    infinityPath a h p s=pathNumerator a h p s/(s:ℂ)^p := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  simp only [infinityPath,pathNumerator,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,div_pow]
  field_simp
  <;> ring

theorem infinityPath_ratio_infty (a h : ℝ) (hh : 0<h) (p : ℕ) (hp : 0<p) (c : ℂ) :
    Tendsto (fun s : ℝ => infinityPath a h p s/(infinityPath a h p s+c)) (𝓝[>] 0) (𝓝 (1:ℂ)) := by
  have hz0 : pathNumerator a h p 0=Complex.I*(h:ℂ) := by simp [pathNumerator,ne_of_gt hp]
  have hn : Complex.I*(h:ℂ)≠0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ne_of_gt hh)
  have hf : ContinuousAt (fun s : ℝ => pathNumerator a h p s/(pathNumerator a h p s+c*(s:ℂ)^p)) 0 := by
    apply ContinuousAt.div (by unfold pathNumerator; fun_prop) (by unfold pathNumerator; fun_prop)
    simpa [hz0,ne_of_gt hp] using hn
  have ht : Tendsto (fun s : ℝ => pathNumerator a h p s/(pathNumerator a h p s+c*(s:ℂ)^p))
      (𝓝[>] 0) (𝓝 (1:ℂ)) := by
    simpa only [hz0,Complex.ofReal_zero,zero_pow (ne_of_gt hp),mul_zero,add_zero,div_self hn] using
      hf.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : (s:ℂ)≠0 := by exact_mod_cast ne_of_gt (show 0<s from hs)
  rw [infinityPath_numerator a h p s (ne_of_gt hs)]
  field_simp
  <;> ring

theorem infinityPath_weight_infty (a h : ℝ) (p : ℕ) (hp : 0<p) :
    Tendsto (fun s : ℝ => infinityPath a h p s*(s:ℂ)^(2*p)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
  have hf : Continuous (fun s : ℝ => pathNumerator a h p s*(s:ℂ)^p) := by unfold pathNumerator; fun_prop
  have ht : Tendsto (fun s : ℝ => pathNumerator a h p s*(s:ℂ)^p) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    simpa only [Complex.ofReal_zero,zero_pow (ne_of_gt hp),mul_zero] using
      (hf.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : (s:ℂ)≠0 := by exact_mod_cast ne_of_gt (show 0<s from hs)
  rw [infinityPath_numerator a h p s (ne_of_gt hs),show 2*p=p*2 by omega,pow_mul]
  field_simp
  <;> ring

noncomputable def infinityMark (k : Fin 4) : ℂ :=
  ((![-AlgebraicData.a1 CatalanCore.GNV.g239,-AlgebraicData.beta CatalanCore.GNV.g239,
    0,-AlgebraicData.beta CatalanCore.GNV.g239] : Fin 4 → ℝ) k : ℂ)

theorem weighted_reference (k : Fin 4) (z : ℂ) (h0 : z≠0) (h1 : z-1≠0) (hi : z+Complex.I≠0) :
    z*Source.physicalReference k z=
      (![(-AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)*(z/(z+Complex.I)),
        (-AlgebraicData.beta CatalanCore.GNV.g239:ℂ)*(z/(z+Complex.I)),0,
        -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)-
          (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)*(z/(z-1))-z/(z+Complex.I)] : Fin 4 → ℂ) k := by
  fin_cases k <;> simp [Source.physicalReference]
  all_goals field_simp [h0,h1,hi]
  all_goals ring

theorem chartPhysical_infinity (k : Fin 4) (a h : ℝ) (hh : 0<h) (p : ℕ) (hp : 0<p)
    (u : ℝ → ℂ) (hu : Continuous u) :
    Tendsto (fun s : ℝ => infinityPath a h p s*chartPhysical k a h p u s)
      (𝓝[>] 0) (𝓝 (infinityMark k)) := by
  have hri := infinityPath_ratio_infty a h hh p hp Complex.I
  have hrm := infinityPath_ratio_infty a h hh p hp (-1)
  have href : Tendsto (fun s : ℝ => infinityPath a h p s*Source.physicalReference k (infinityPath a h p s))
      (𝓝[>] 0) (𝓝 (infinityMark k)) := by
    have he : (fun s : ℝ => infinityPath a h p s*Source.physicalReference k (infinityPath a h p s))=ᶠ[𝓝[>] (0:ℝ)]
        (fun s => (![(-AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)*(infinityPath a h p s/(infinityPath a h p s+Complex.I)),
          (-AlgebraicData.beta CatalanCore.GNV.g239:ℂ)*(infinityPath a h p s/(infinityPath a h p s+Complex.I)),0,
          -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)-(AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)*
            (infinityPath a h p s/(infinityPath a h p s-1))-infinityPath a h p s/(infinityPath a h p s+Complex.I)] : Fin 4 → ℂ) k) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs
      have hz := infinityPath_upper a hh p hs
      apply weighted_reference
      · intro he; simpa [he] using hz
      · intro he; have he' := sub_eq_zero.mp he; simpa [he'] using hz
      · intro he; have he' := congrArg Complex.im he; simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at he'; linarith
    apply Tendsto.congr' he.symm
    fin_cases k
    · simpa [infinityMark] using hri.const_mul (-AlgebraicData.a1 CatalanCore.GNV.g239:ℂ)
    · simpa [infinityMark] using hri.const_mul (-AlgebraicData.beta CatalanCore.GNV.g239:ℂ)
    · simpa [infinityMark] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) (𝓝[>] 0) (𝓝 0))
    · have hconst : Tendsto (fun _ : ℝ => -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))
          (𝓝[>] 0) (𝓝 (-(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ))) := tendsto_const_nhds
      have ht := (hconst.sub (hrm.const_mul (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ))).sub hri
      have hl : -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)-
          (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)*1-1=-(AlgebraicData.beta CatalanCore.GNV.g239:ℂ) := by
        norm_num [AlgebraicData.beta,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
      rw [hl] at ht
      simpa [infinityMark,sub_eq_add_neg] using ht

  have he := (infinityPath_weight_infty a h p hp).mul
    ((hu.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0))
  have ht := href.add he
  simpa only [chartPhysical,mul_add,mul_assoc,zero_mul,add_zero] using ht

#print axioms chartPhysical_infinity
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
