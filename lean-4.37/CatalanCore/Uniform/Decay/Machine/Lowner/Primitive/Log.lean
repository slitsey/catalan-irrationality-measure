module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Geometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

/-- The smooth positive factor of the logarithmic zero at a charge. -/
noncomputable def smoothFactor (ξ η x t : ℝ) : ℝ :=
  2*w ξ η t/(η*(w ξ η t+1/w ξ η x)^2)

 theorem logDen_positive (ξ η x t : ℝ) (hη : 0 < η) :
    0 < w ξ η t+1/w ξ η x := by
  have ht := w_positive ξ η t hη
  have hx := w_positive ξ η x hη
  positivity

 theorem smoothFactor_positive (ξ η x t : ℝ) (hη : 0 < η) :
    0 < smoothFactor ξ η x t := by
  have ht := w_positive ξ η t hη
  have hd := logDen_positive ξ η x t hη
  unfold smoothFactor
  positivity

 theorem smoothFactor_continuous (ξ η x : ℝ) (hη : 0 < η) :
    Continuous (smoothFactor ξ η x) := by
  unfold smoothFactor
  have hw := w_continuous ξ η
  have hd : Continuous fun t => w ξ η t+1/w ξ η x := hw.add continuous_const
  exact (continuous_const.mul hw).div (continuous_const.mul (hd.pow 2)) (fun t => by
    have hp := logDen_positive ξ η x t hη
    positivity)

 theorem w_difference_product (ξ η x t : ℝ) (hη : 0 < η) :
    (w ξ η t-w ξ η x)*(w ξ η t+1/w ξ η x) = 2*w ξ η t*(t-x)/η := by
  have ht := ne_of_gt (w_positive ξ η t hη)
  have hx := ne_of_gt (w_positive ξ η x hη)
  calc
    _ = w ξ η t*((w ξ η t-(w ξ η t)⁻¹)-(w ξ η x-(w ξ η x)⁻¹)) := by
      field_simp [ht,hx]
      <;> ring
    _ = _ := by rw [w_sub_inv ξ η t hη,w_sub_inv ξ η x hη]; ring

 theorem logRatio_factor (ξ η x t : ℝ) (hη : 0 < η) :
    (w ξ η t-w ξ η x)/(w ξ η t+1/w ξ η x) = (t-x)*smoothFactor ξ η x t := by
  have hd := ne_of_gt (logDen_positive ξ η x t hη)
  calc
    _ = ((w ξ η t-w ξ η x)*(w ξ η t+1/w ξ η x))/(w ξ η t+1/w ξ η x)^2 := by
      field_simp [hd]
      <;> ring
    _ = _ := by
      rw [w_difference_product ξ η x t hη]
      unfold smoothFactor
      field_simp [hd,ne_of_gt hη]
      <;> ring

/-- The singularity is exactly the continuous function s*log|s| plus a smooth term. -/
theorem term_split (ξ η x t : ℝ) (hη : 0 < η) :
    term ξ η x t = (t-x)*Real.log (t-x)+(t-x)*Real.log (smoothFactor ξ η x t) := by
  by_cases htx : t=x
  · subst t
    simp [term]
  · have hx := ne_of_gt (smoothFactor_positive ξ η x t hη)
    unfold term ell
    rw [Real.log_abs, logRatio_factor ξ η x t hη,
      Real.log_mul (sub_ne_zero.mpr htx) hx]
    ring

 theorem term_continuous (ξ η x : ℝ) (hη : 0 < η) : Continuous (term ξ η x) := by
  have hsplit : term ξ η x = fun t =>
      (t-x)*Real.log (t-x)+(t-x)*Real.log (smoothFactor ξ η x t) := by
    funext t
    exact term_split ξ η x t hη
  rw [hsplit]
  have hc := continuous_id.sub (continuous_const (y := x))
  exact (Real.continuous_mul_log.comp hc).add
    (hc.mul ((smoothFactor_continuous ξ η x hη).log
      (fun t => ne_of_gt (smoothFactor_positive ξ η x t hη))))

 theorem ell_hasDerivAt (ξ η x t : ℝ) (hη : 0 < η) (htx : t ≠ x) :
    HasDerivAt (ell ξ η x) (R ξ η x/(R ξ η t*(t-x))) t := by
  let a := w ξ η t
  let b := w ξ η x
  let d := a+1/b
  let rt := R ξ η t
  have ha : a ≠ 0 := ne_of_gt (w_positive ξ η t hη)
  have hb : b ≠ 0 := ne_of_gt (w_positive ξ η x hη)
  have hd : d ≠ 0 := ne_of_gt (logDen_positive ξ η x t hη)
  have hr : rt ≠ 0 := ne_of_gt (R_positive ξ η t hη)
  have hab : a-b ≠ 0 := sub_ne_zero.mpr (fun h => htx (w_injective ξ η hη h))
  have hw := w_hasDerivAt ξ η t hη
  have hfrac := (hw.sub_const b).div (hw.add_const (1/b)) hd
  have hlog := hfrac.log (div_ne_zero hab hd)
  change HasDerivAt _ (((a/rt*d-(a-b)*(a/rt))/d^2)/((a-b)/d)) t at hlog
  have hprod : (a-b)*d = 2*a*(t-x)/η := w_difference_product ξ η x t hη
  have hsum : b+1/b = 2*R ξ η x/η := by simpa only [one_div] using w_add_inv ξ η x hη
  have he : ((a/rt*d-(a-b)*(a/rt))/d^2)/((a-b)/d) = R ξ η x/(rt*(t-x)) := by
    calc
      _ = a*(b+1/b)/(rt*((a-b)*d)) := by
        dsimp [d]
        field_simp [ha,hb,hd,hr,hab]
        <;> ring
      _ = a*(2*R ξ η x/η)/(rt*(2*a*(t-x)/η)) := by rw [hsum,hprod]
      _ = _ := by field_simp [ha,hr,ne_of_gt hη,sub_ne_zero.mpr htx] <;> ring
  rw [he] at hlog
  have hfun : ell ξ η x = fun u => Real.log ((w ξ η u-w ξ η x)/(w ξ η u+1/w ξ η x)) := by
    funext u
    exact Real.log_abs _
  rw [hfun]
  simpa only [Pi.div_apply,b,rt] using hlog

 theorem term_hasDerivAt (ξ η x t : ℝ) (hη : 0 < η) (htx : t ≠ x) :
    HasDerivAt (term ξ η x) (ell ξ η x t+R ξ η x/R ξ η t) t := by
  have hd := ((hasDerivAt_id t).sub_const x).mul (ell_hasDerivAt ξ η x t hη htx)
  convert hd using 1
  · rfl
  · simp only [id_eq]
    field_simp [ne_of_gt (R_positive ξ η t hη),sub_ne_zero.mpr htx]
    <;> ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


