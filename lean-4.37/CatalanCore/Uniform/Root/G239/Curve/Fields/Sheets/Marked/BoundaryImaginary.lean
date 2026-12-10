module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryRank
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_im_signed_positive {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ t ∈ J, t ≠ 0) (hJca : ∀ t ∈ J, t ≠ d.ca)
    (r : ℂ → ℂ) (hra : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0) (σ : ℝ)
    {x : ℝ} (hx : x ∈ J) (hs : 0 < σ*(boundaryValue r x).im) :
    ∀ t ∈ J, 0 < σ*(boundaryValue r t).im := by
  have hσ : σ ≠ 0 := by intro he; rw [he,zero_mul] at hs; exact lt_irrefl _ hs
  have hxn : (boundaryValue r x).im ≠ 0 := by intro he; rw [he,mul_zero] at hs; exact lt_irrefl _ hs
  have hn (t : ℝ) (ht : t ∈ J) : σ*(boundaryValue r t).im ≠ 0 :=
    mul_ne_zero hσ (fun he => hxn ((boundary_reality_constant h I hJ hJI hJ0 hJca r hra hrq hx ht).mpr he))
  have hc : ContinuousOn (fun t : ℝ => σ*(boundaryValue r t).im) J := by
    intro t ht
    obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I (hJI ht) (hJ0 t ht) r hra hrq
    exact (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (boundaryValue_real_analytic hF he).continuousAt)).continuousWithinAt
  intro t ht
  exact hJ.lt_of_ne hc hn ⟨x,hx,hs⟩ ht

theorem conjugate_pair_im_sign {f g A B t : ℂ} (hconj : star f=g)
    (hf : f=A+B*t) (hg : g=A-B*t) (hti : t.im=0) (htr : 0 < t.re) (hB : B.im < 0) :
    f.im < 0 ∧ 0 < g.im := by
  have he : f-g=2*B*t := by rw [hf,hg]; ring
  have him := congrArg Complex.im he
  have hci := congrArg Complex.im hconj
  simp only [Complex.star_def,Complex.conj_im] at hci
  norm_num only [Complex.sub_im,Complex.mul_im,Complex.mul_re,
    show (2 : ℂ).re=2 from rfl,show (2 : ℂ).im=0 from rfl,hti,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at him
  constructor <;> nlinarith [mul_neg_of_neg_of_pos hB htr]

#print axioms boundary_im_signed_positive
#print axioms conjugate_pair_im_sign
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked