module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealGerms
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SimpleRank
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.EndpointLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Nonzero
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem quartic_pair_coefficient_nonzero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {a : ℝ} (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂])
    (r : Fin 4 → ℂ → ℂ) (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (i j : Fin 4) (hij : i ≠ j) {A B : ℂ → ℂ}
    (hA : AnalyticAt ℂ A (a : ℂ)) (hB : AnalyticAt ℂ B (a : ℂ))
    (he : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      upperExtension (r i) z=A z+B z*(z-a)^(1/2 : ℂ) ∧
      upperExtension (r j) z=A z-B z*(z-a)^(1/2 : ℂ)) :
    d.G (A a) a=0 ∧ d.Gy (A a) a=0 ∧ B a ≠ 0 := by
  letI := upper_real_nhds_neBot a
  have ht := pair_upper_limits hA hB he
  have htr : Tendsto (r i) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (A a)) := by
    apply ht.1.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact upperExtension_upper (r i) hz
  have hts : Tendsto (r j) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (A a)) := by
    apply ht.2.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact upperExtension_upper (r j) hz
  have hrr (k : Fin 4) : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), d.G (r k z) z=0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hrq k z hz
  have hroot : d.G (A a) a=0 := by
    have hg := (quartic_analytic d ((a : ℂ),A a)).continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds htr)
    exact tendsto_nhds_unique hg (tendsto_const_nhds.congr' ((hrr i).mono (fun z hz => hz.symm)))
  have hGy : d.Gy (A a) a=0 := by
    by_contra hn
    have hsame := roots_eventually_equal d (tendsto_id.mono_left nhdsWithin_le_nhds) htr hts hroot hn (hrr i) (hrr j)
    have hw : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), z ≠ d.w :=
      (eventually_ne_nhds (upper_ne_real h.w_im a).symm).filter_mono nhdsWithin_le_nhds
    obtain ⟨z,⟨hz,hzi⟩,hzw⟩ := ((hsame.and self_mem_nhdsWithin).and hw).exists
    exact hij (hri z hzi hzw hz)
  have hGt := (ranked_double_is_simple_end h a ha (A a) hroot hGy).2
  refine ⟨hroot,hGy,coefficient_ne_zero_of_Gt d hA hB hGy hGt ?_⟩
  filter_upwards [he.filter_mono (upper_le_punctured_real a),self_mem_nhdsWithin] with z hz hzi
  have heq := (hz hzi.le).1
  rw [upperExtension_upper (r i) hzi] at heq
  have hr := hrq i z hzi
  rw [heq] at hr
  simpa only [Complex.sqrt,one_div] using hr

#print axioms quartic_pair_coefficient_nonzero
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked