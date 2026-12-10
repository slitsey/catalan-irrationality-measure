module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.AllRootsReal
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Basic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem simple_root_real_of_four_real_near {P : Parameters} (d : AlgebraicData P)
    {a : ℝ} {J : Set ℝ} (ha : a ∈ closure J)
    (hd : ∀ x ∈ J, (d.GPolynomial x).natDegree=4)
    (hc : ∀ x ∈ J, Set.ncard {y : ℝ | d.G y x=0}=4)
    {y : ℂ} (hy : d.G y a=0) (hs : d.Gy y a ≠ 0) : y.im=0 := by
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  obtain ⟨F,hF,hFy,hFq,_⟩ := quartic_local_root d hy hs
  have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[J] a) (𝓝 (a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ x : ℝ in 𝓝[J] a, (F x).im=0 := by
    filter_upwards [hcast.eventually hFq,self_mem_nhdsWithin] with x hx hxJ
    have hp : d.GPolynomial x ≠ 0 := by intro hzero; have hh := hd x hxJ; rw [hzero,natDegree_zero] at hh; norm_num at hh
    apply all_roots_real_of_real_count (d.GPolynomial x) hp
    · rw [hd x hxJ]
      simpa only [Polynomial.IsRoot.def,AlgebraicData.G] using hc x hxJ
    · simpa only [Polynomial.IsRoot.def,AlgebraicData.G] using hx
  have hl := Complex.continuous_im.continuousAt.tendsto.comp (hF.continuousAt.tendsto.comp hcast)
  have hh := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (he.mono (fun x hx => hx.symm)))
  simpa only [hFy] using hh

set_option maxHeartbeats 800000 in
theorem minus_one_physical_roots_real {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : ℂ} (hy : d.G y (-1)=0) : y.im=0 := by
  have hs : d.Gy y (-1) ≠ 0 := by
    have ha : Polynomial.aeval y (d.GPolynomial (-1))=0 := by
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G] using hy
    simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy] using h.regular_minus_one.2.aeval_derivative_ne_zero ha
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  apply simple_root_real_of_four_real_near d (a := (-1 : ℝ)) (y := y) (J := Set.Ioo (-1) e.cb)
    (by rw [closure_Ioo ho1.ne]; exact ⟨le_rfl,ho1.le⟩) _ _
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hy)
    (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hs)
  · intro x hx
    have h0 : x ≠ 0 := by intro he; rw [he] at hx; linarith [hx.2]
    have h1 : x ≠ 1 := by intro he; rw [he] at hx; linarith [hx.2]
    have hm : x ≠ -1 := ne_of_gt hx.1
    exact h.degree x (by exact_mod_cast h0) (by exact_mod_cast h1) (by exact_mod_cast hm)
  · intro x hx
    have h0 : x ≠ 0 := by intro he; rw [he] at hx; linarith [hx.2]
    have hca : x ≠ d.ca := by intro he; rw [he] at hx; have hh := h.ca_between.1; linarith [hx.2]
    simpa [Ends.interval] using h.real_root_counts 2 x hx h0 hca

#print axioms simple_root_real_of_four_real_near
#print axioms minus_one_physical_roots_real
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
