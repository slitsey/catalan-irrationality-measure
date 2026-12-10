module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SortedEndpoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem left_endpoint_sorted_pair {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℂ) (y : ℝ),
      (∀ x < e.uL, StrictMono (fun i => (boundaryValue (r (σ i)) x).re)) ∧
      (∀ i, d.G (v i) e.uL=0 ∧ (v i).im=0 ∧ Tendsto (r (σ i)) (𝓝[{z : ℂ | 0 < z.im}] (e.uL : ℂ)) (𝓝 (v i))) ∧
      (∀ i, v i=(y : ℂ) ↔ i=0 ∨ i=1) ∧ d.G y e.uL=0 ∧ d.Gy y e.uL=0 := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have h0 : ∀ x ∈ Set.Iio e.uL, x ≠ 0 := by intro x hx he; change x < e.uL at hx; rw [he] at hx; linarith
  have hca : ∀ x ∈ Set.Iio e.uL, x ≠ d.ca := by
    intro x hx he; change x < e.uL at hx; rw [he] at hx; have ha := h.ca_between.1; linarith
  have hc : ∀ x ∈ Set.Iio e.uL, Set.ncard {y : ℝ | d.G y x=0}=4 := by
    intro x hx
    simpa only [Ends.interval,Matrix.cons_val_zero] using h.real_root_counts 0 x hx (h0 x hx) (hca x hx)
  have ha0 : e.uL ≠ 0 := by linarith
  have ha1 : e.uL ≠ 1 := by linarith
  have ham : e.uL ≠ -1 := by linarith
  obtain ⟨σ,v,hs,hv,hm,hf⟩ := sorted_endpoint_limits h 0 isPreconnected_Iio nonempty_Iio
    (by intro x hx; exact hx) h0 hca hc e.uL (by simp [closure_Iio]) ha0 ha1 ham r hra hrq hri
  obtain ⟨y,hy,hdy,hddy,hty,hmin⟩ := minimum_uL_double h
  have hd := h.degree (e.uL : ℂ) (by exact_mod_cast ha0) (by exact_mod_cast ha1) (by exact_mod_cast ham)
  have hp : d.GPolynomial e.uL ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have hl : (d.GPolynomial e.uL).coeff 4 ≠ 0 := by
    rw [← hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
  have hle (i : Fin 4) : y ≤ (v i).re := by
    apply hmin
    have he : ((v i).re : ℂ)=v i := Complex.ext (by simp) (by simp only [Complex.ofReal_im,(hv i).2.1])
    rw [he]
    exact (hv i).1
  have hpair := minimum_ordered_double_limits hl v hf (fun i => (hv i).2.1) hm y hle
    (by simpa only [Polynomial.IsRoot.def,AlgebraicData.G] using hy)
    (by simpa only [Polynomial.IsRoot.def,AlgebraicData.Gy] using hdy)
    (by simpa only [AlgebraicData.Gyy] using hddy)
  exact ⟨σ,v,y,hs,hv,hpair,hy,hdy⟩

#print axioms left_endpoint_sorted_pair
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
