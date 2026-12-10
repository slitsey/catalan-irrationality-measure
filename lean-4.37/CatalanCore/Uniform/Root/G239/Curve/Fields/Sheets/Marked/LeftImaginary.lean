module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LeftCoefficientSign
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryImaginary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem left_band_imaginary_sign {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (horder : ∀ x < e.uL, (boundaryValue (r 2) x).re < (boundaryValue (r 0) x).re) :
    ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im < 0 ∧ 0 < (boundaryValue (r 2) x).im := by
  obtain ⟨A,B,hA,hB,hBre,hBim,hform⟩ := left_endpoint_coefficient_sign h r hra hrq hri hconj horder
  let J : Set ℝ := Set.Ioo e.uL (-1)
  have ho := e.order.1
  have hcl : e.uL ∈ closure J := by rw [show J=Set.Ioo e.uL (-1) from rfl,closure_Ioo ho.ne]; exact ⟨le_rfl,ho.le⟩
  haveI : NeBot (𝓝[J] e.uL) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[J] e.uL) (𝓝 (e.uL : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcastp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[J] e.uL) (𝓝[≠] (e.uL : ℂ)) := by
    apply tendsto_inf.mpr
    refine ⟨hcast,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_injective.ne (ne_of_gt hx.1)
  have hbn : ∀ᶠ x : ℝ in 𝓝[J] e.uL, (B x).im < 0 :=
    ((Complex.continuous_im.continuousAt.comp hB.continuousAt).tendsto.comp hcast).eventually (isOpen_Iio.mem_nhds hBim)
  have hnear : ∀ᶠ x : ℝ in 𝓝[J] e.uL,
      (boundaryValue (r 0) x).im < 0 ∧ 0 < (boundaryValue (r 2) x).im := by
    filter_upwards [hcastp.eventually hform,hbn,self_mem_nhdsWithin] with x hx hbx hxJ
    have hf := (hx (by simp)).1
    have hg := (hx (by simp)).2
    simp only [upper_extension_real_value] at hf hg
    have ht := halfPower_positive (sub_pos.mpr hxJ.1)
    have ht' : (((x : ℂ)-e.uL)^(1/2 : ℂ)).im=0 ∧ 0 < (((x : ℂ)-e.uL)^(1/2 : ℂ)).re := by
      simpa only [Complex.ofReal_sub] using ht
    have hc : star (boundaryValue (r 0) x)=boundaryValue (r 2) x := by
      simpa only [Equiv.swap_apply_left] using hconj x hxJ 0
    exact conjugate_pair_im_sign hc hf hg ht'.1 ht'.2 hbx
  obtain ⟨x,hx,hneg⟩ := ((show ∀ᶠ x in 𝓝[J] e.uL, x ∈ J from self_mem_nhdsWithin).and
    (hnear.mono (fun x hx => hx.1))).exists
  have hJ0 : ∀ t ∈ J, t ≠ 0 := by intro t ht he; rw [he] at ht; linarith [ht.2]
  have hJca : ∀ t ∈ J, t ≠ d.ca := by
    intro t ht he; rw [he] at ht; have hs := e.order.2.2.2.1; have hca := h.ca_between.1; linarith [ht.2]
  have hprop := boundary_im_signed_positive h 1 isPreconnected_Ioo (fun _ ht => ht) hJ0 hJca
    (r 0) (hra 0) (hrq 0) (-1) hx (by nlinarith)
  intro t ht
  have hp := hprop t ht
  have hc := congrArg Complex.im (hconj t ht 0)
  simp only [Complex.star_def,Complex.conj_im,Equiv.swap_apply_left] at hc
  constructor <;> nlinarith

#print axioms left_band_imaginary_sign
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked