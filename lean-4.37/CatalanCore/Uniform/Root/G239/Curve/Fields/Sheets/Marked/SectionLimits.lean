module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.UpperLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.GlobalEnumeration
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

theorem quartic_sections_limit_factorization {F : ℂ → ℂ[X]} {a : ℂ} {U : Set ℂ}
    (hU : Convex ℝ U) (ha : a ∈ closure U) (r : Fin 4 → ℂ → ℂ)
    (hc : ∀ i, ContinuousOn (r i) U)
    (hcoeff : ∀ i < 5, ContinuousAt (fun z => (F z).coeff i) a)
    (hlead : (F a).coeff 4 ≠ 0) (hdeg : ∀ᶠ z in 𝓝 a, (F z).natDegree = 4)
    (hr : ∀ i, ∀ᶠ z in 𝓝[U] a, (F z).IsRoot (r i z))
    (hi : ∀ᶠ z in 𝓝[U] a, Function.Injective (fun i => r i z)) :
    ∃ v : Fin 4 → ℂ, (∀ i, (F a).IsRoot (v i) ∧ Tendsto (r i) (𝓝[U] a) (𝓝 (v i))) ∧
      F a = C ((F a).coeff 4)*∏ i : Fin 4, (X-C (v i)) := by
  haveI : NeBot (𝓝[U] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  choose v hvr hvt using fun i => polynomial_section_limit hU ha (hc i) hcoeff hlead hdeg (hr i)
  exact ⟨v,fun i => ⟨hvr i,hvt i⟩,polynomial_limit_factorization hcoeff hdeg
    (tendsto_id.mono_left nhdsWithin_le_nhds) r v hi hr hvt⟩

theorem upper_roots_real_limit_factorization {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e) (a : ℝ)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1) (r : Fin 4 → ℂ → ℂ)
    (hc : ∀ i, ContinuousOn (r i) {z : ℂ | 0 < z.im})
    (hr : ∀ i z, 0 < z.im → d.G (r i z) z = 0)
    (hi : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ v : Fin 4 → ℂ, (∀ i, d.G (v i) a = 0 ∧
      Tendsto (r i) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (v i))) ∧
      d.GPolynomial a = C ((d.GPolynomial a).coeff 4)*∏ i : Fin 4, (X-C (v i)) := by
  have hd := h.degree a (by exact_mod_cast ha0) (by exact_mod_cast ha1) (by exact_mod_cast ham)
  have hp : d.GPolynomial a ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have hn : (d.GPolynomial a).coeff 4 ≠ 0 := by rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
  have hrl (i : Fin 4) : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), (d.GPolynomial z).IsRoot (r i z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [AlgebraicData.G,Polynomial.IsRoot.def] using hr i z hz
  have hinj : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), Function.Injective (fun i => r i z) := by
    filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds (upper_ne_real h.w_im a).symm).filter_mono nhdsWithin_le_nhds]
      with z hz hzw
    exact hi z hz hzw
  obtain ⟨v,hv,hf⟩ := quartic_sections_limit_factorization (convex_halfSpace_im_gt 0)
    (real_mem_closure_upper a) r hc
    (fun i hi => (RealRootRankCore.coefficient_continuous d i).continuousAt) hn (quartic_degree_near d hd) hrl hinj
  exact ⟨v,fun i => ⟨by simpa only [AlgebraicData.G,Polynomial.IsRoot.def] using (hv i).1,(hv i).2⟩,hf⟩
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
