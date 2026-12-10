module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.OrdinaryPoint
public import CatalanCore.Uniform.Root.G239.Curve.Loop.NodeCentreBound
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def heightNodeCentre : ℂ :=
  KernelPoint.complexPair (unitCentre[6]!,unitCentre[7]!)/(unitScale : ℂ)

theorem heightNodeCentre_parts :
    heightNodeCentre.re=(unitCentre[6]!:ℝ)/(unitScale:ℝ) ∧
    heightNodeCentre.im=(unitCentre[7]!:ℝ)/(unitScale:ℝ) := by
  have hs : (unitScale:ℂ)=((unitScale:ℝ):ℂ) := by simp
  constructor <;> simp only [heightNodeCentre,hs,Complex.div_ofReal_re,Complex.div_ofReal_im,
    KernelPoint.complexPair,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero]

theorem family_height_node_centre_small (t : NodeParameter) :
    ‖(familyData t).w-heightNodeCentre‖ ≤ 1/1000000 := by
  have h4 := familyCoordinate_bound t 4
  have h5 := familyCoordinate_bound t 5
  change |(familyData t).w.re-(unitCentre[6]!:ℝ)/(unitScale:ℝ)| ≤ boxRadius 4 at h4
  change |(familyData t).w.im-(unitCentre[7]!:ℝ)/(unitScale:ℝ)| ≤ boxRadius 5 at h5
  have hh := Complex.norm_le_abs_re_add_abs_im ((familyData t).w-heightNodeCentre)
  simp only [Complex.sub_re,Complex.sub_im,heightNodeCentre_parts.1,heightNodeCentre_parts.2] at hh
  apply (hh.trans (add_le_add h4 h5)).trans
  norm_num [boxRadius,familyDelta,unitScale]

private theorem height_inverse_difference (a b : ℂ) (δ : ℝ)
    (hb : 1 ≤ ‖b‖) (hd : ‖a-b‖ ≤ δ) (hδ : δ ≤ 1/2) :
    ‖a⁻¹-b⁻¹‖ ≤ 2*δ := by
  have ha : (1/2 : ℝ) ≤ ‖a‖ := by
    have hh := norm_sub_le b a
    have he : b-a+a=b := by ring
    have ht := norm_add_le (b-a) a
    rw [he, norm_sub_rev] at ht
    linarith
  have han : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbn : b ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [inv_sub_inv han hbn, norm_div, norm_mul, norm_sub_rev]
  have hp : (1/2 : ℝ) ≤ ‖a‖*‖b‖ := by
    nlinarith [norm_nonneg a, norm_nonneg b]
  apply (div_le_iff₀ (by positivity : 0 < ‖a‖*‖b‖)).2
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  nlinarith

/-- The rational trace changes by at most eight times the node displacement. -/
theorem height_two_trace_change (a b : ℂ) (δ : ℝ)
    (hb : 1 ≤ ‖b‖) (hb1 : 1 ≤ ‖b-1‖)
    (hd : ‖a-b‖ ≤ δ) (hδ : δ ≤ 1/2) :
    ‖((18:ℂ)/232/(a-1)-(665:ℂ)/232/a)-
      ((18:ℂ)/232/(b-1)-(665:ℂ)/232/b)‖ ≤ 8*δ := by
  have h0 := height_inverse_difference a b δ hb hd hδ
  have h1 := height_inverse_difference (a-1) (b-1) δ hb1
    (by simpa only [sub_sub_sub_cancel_right] using hd) hδ
  have he : ((18:ℂ)/232/(a-1)-(665:ℂ)/232/a)-
      ((18:ℂ)/232/(b-1)-(665:ℂ)/232/b) =
      ((18:ℂ)/232)*((a-1)⁻¹-(b-1)⁻¹)-((665:ℂ)/232)*(a⁻¹-b⁻¹) := by
    simp only [div_eq_mul_inv]; ring
  rw [he]
  have hh := norm_sub_le (((18:ℂ)/232)*((a-1)⁻¹-(b-1)⁻¹))
    (((665:ℂ)/232)*(a⁻¹-b⁻¹))
  simp only [norm_mul, norm_div, Complex.norm_ofNat] at hh
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  nlinarith

#print axioms family_height_node_centre_small
#print axioms height_two_trace_change
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
