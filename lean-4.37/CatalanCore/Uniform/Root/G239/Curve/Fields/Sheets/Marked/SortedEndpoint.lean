module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundarySorting
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OrderedLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SectionLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SimpleRank
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

theorem sorted_endpoint_limits {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J) (hJn : J.Nonempty)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    (hcount : ∀ x ∈ J, Set.ncard {y : ℝ | d.G y x=0}=4)
    (a : ℝ) (ha : a ∈ closure J) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1)
    (r : Fin 4 → ℂ → ℂ) (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℂ),
      (∀ x ∈ J, StrictMono (fun i => (boundaryValue (r (σ i)) x).re)) ∧
      (∀ i, d.G (v i) a=0 ∧ (v i).im=0 ∧
        Tendsto (r (σ i)) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (v i))) ∧
      Monotone (fun i => (v i).re) ∧
      d.GPolynomial a=C ((d.GPolynomial a).coeff 4)*∏ i : Fin 4, (X-C (v i)) := by
  obtain ⟨σ,hσ⟩ := exists_boundary_sorting h I hJ hJn hJI hJ0 hJca hcount r hra hrq hri
  obtain ⟨v,hv,hf⟩ := upper_roots_real_limit_factorization h a ha0 ha1 ham (fun i => r (σ i))
    (fun i => (hra (σ i)).continuousOn) (fun i => hrq (σ i))
    (fun z hz hzw => (hri z hz hzw).comp σ.injective)
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hb (i : Fin 4) : Tendsto (fun x : ℝ => boundaryValue (r (σ i)) x) (𝓝[J] a) (𝓝 (v i)) := by
    have hl : Tendsto (fun z : ℂ => (1 : ℂ)*r (σ i) z)
        (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (v i)) := by simpa only [one_mul] using (hv i).2
    simpa only [one_mul] using boundary_profile_limit hl
      (fun x hx => exists_upper_boundary_germ h I (hJI hx) (hJ0 x hx) (r (σ i)) (hra (σ i)) (hrq (σ i)))
      (fun _ _ => continuousAt_const)
  have he := ordered_limits_real (fun i x => boundaryValue (r (σ i)) x) v hb
    ((show ∀ᶠ x in 𝓝[J] a, x ∈ J from self_mem_nhdsWithin).mono (fun x hx i => (hσ x hx).1 i))
    ((show ∀ᶠ x in 𝓝[J] a, x ∈ J from self_mem_nhdsWithin).mono (fun x hx => (hσ x hx).2))
  exact ⟨σ,v,fun x hx => (hσ x hx).2,fun i => ⟨(hv i).1,he.1 i,(hv i).2⟩,he.2,hf⟩

#print axioms sorted_endpoint_limits
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
