module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MobiusLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.DoubleFiber
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealLimitOfFullFiber
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_spectators_finite {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (h0 : Tendsto (r 0) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (cobounded ℂ))
    (h2 : Tendsto (r 2) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (cobounded ℂ)) :
    ∀ i : Fin 4, i ≠ 0 → i ≠ 2 → ∃ c : ℝ, d.G c (-1)=0 ∧
      Tendsto (r i) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (𝓝 (c : ℂ)) := by
  classical
  let a : ℝ := -1
  letI := upper_real_nhds_neBot a
  have hp : d.G Complex.I (a : ℂ) ≠ 0 := by
    intro he
    have hi := minus_one_physical_roots_real h (by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using he)
    norm_num at hi
  obtain ⟨v,hv,hf⟩ := mobius_upper_limits h a hp r hra hrq hri
  have hd : (d.GPolynomial (a : ℂ)).natDegree=2 := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using h.regular_minus_one.1
  have hdouble := mobius_degree_two_zero_double d hd
  have hcount := double_root_fiber_card hp v hf hdouble.1 hdouble.2.1 hdouble.2.2
  have hlim0 : Tendsto (fun z : ℂ => (r 0 z-Complex.I)⁻¹)
      (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 0) := by
    have ht := Filter.tendsto_inv₀_cobounded.comp (tendsto_cobounded_sub_const h0 Complex.I)
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,Function.comp_def] using ht
  have hlim2 : Tendsto (fun z : ℂ => (r 2 z-Complex.I)⁻¹)
      (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 0) := by
    have ht := Filter.tendsto_inv₀_cobounded.comp (tendsto_cobounded_sub_const h2 Complex.I)
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one,Function.comp_def] using ht
  have hv0 : v 0=0 := tendsto_nhds_unique (hv 0).2 hlim0
  have hv2 : v 2=0 := tendsto_nhds_unique (hv 2).2 hlim2
  let S : Finset (Fin 4) := Finset.univ.filter (fun i => v i=0)
  have hS : S.card=2 := hcount
  have hsub : ({0,2} : Finset (Fin 4)) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [S,hv0,hv2]
  have hEq : ({0,2} : Finset (Fin 4))=S := Finset.eq_of_subset_of_card_le hsub (by rw [hS]; norm_num)
  intro i hi0 hi2
  have hvi : v i ≠ 0 := by
    intro he
    have hi : i ∈ S := by simp [S,he]
    rw [← hEq] at hi
    simpa only [Finset.mem_insert,Finset.mem_singleton,hi0,hi2,false_or] using hi
  let c : ℂ := Complex.I+(v i)⁻¹
  have hraw : Tendsto (r i) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c) := by
    have ht : Tendsto (fun z : ℂ => Complex.I+((r i z-Complex.I)⁻¹)⁻¹)
        (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c) := tendsto_const_nhds.add ((hv i).2.inv₀ hvi)
    apply ht.congr'
    exact Eventually.of_forall (fun z => by change Complex.I+((r i z-Complex.I)⁻¹)⁻¹=r i z; rw [inv_inv]; ring)
  have hroot : d.G c (a : ℂ)=0 := by
    have ht := (RealRootRankCore.quartic_analytic d ((a : ℂ),c)).continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hraw)
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hrq i z hz).symm
  have hroot' : d.G c (-1)=0 := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hroot
  have hcim := minus_one_physical_roots_real h hroot'
  have hec : (c.re : ℂ)=c := Complex.ext (by simp) (by simp only [Complex.ofReal_im,hcim])
  refine ⟨c.re,by rwa [hec],?_⟩
  rw [hec]
  simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hraw

#print axioms minus_one_spectators_finite
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked