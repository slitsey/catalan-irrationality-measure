module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Constancy
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def power (a : Fin 4) : ℝ := (![1,0,0,-1] : Fin 4 → ℝ) a

theorem real_atTop_upper : Tendsto (fun x : ℝ => (x : ℂ)) atTop
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_norm_atTop_iff_cobounded.mp
    apply (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  · exact tendsto_principal.mpr (Eventually.of_forall (fun _ => by simp))

theorem real_atBot_upper : Tendsto (fun x : ℝ => (x : ℂ)) atBot
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_neg_atBot_atTop.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx]
  · exact tendsto_principal.mpr (Eventually.of_forall (fun _ => by simp))

theorem g_im_atTop {P : Parameters} (C : Curve P) (a : Fin 4) :
    Tendsto (fun x : ℝ => (C.g a x).im) atTop (𝓝 0) := by
  have hh := Complex.continuous_im.continuousAt.tendsto.comp ((C.g_infty a).comp real_atTop_upper)
  simp only [Complex.ofReal_im] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  fin_cases a <;> simp [Function.comp_def, Complex.sub_im, Complex.mul_im, Complex.log_im,
    Complex.arg, hx.le]

theorem g_im_atBot {P : Parameters} (C : Curve P) (a : Fin 4) :
    Tendsto (fun x : ℝ => (C.g a x).im) atBot (𝓝 (power a * Real.pi)) := by
  have hh := Complex.continuous_im.continuousAt.tendsto.comp ((C.g_infty a).comp real_atBot_upper)
  simp only [Complex.ofReal_im] at hh
  have hh' := hh.add_const (power a * Real.pi)
  simp only [zero_add] at hh'
  apply hh'.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  fin_cases a <;> simp [Function.comp_def, power, Complex.sub_im, Complex.mul_im,
    Complex.log_im, Complex.arg, not_le.mpr hx]

theorem imaginary_atTop {P : Parameters} (C : Curve P) (a : Fin 4) :
    Tendsto (imaginary C a) atTop (𝓝 0) := by
  apply (g_im_atTop C a).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [imaginary, angle_positive_ray hx]

theorem imaginary_atBot {P : Parameters} (C : Curve P) (a : Fin 4) :
    Tendsto (imaginary C a) atBot (𝓝 ((power a - coefficient P a) * Real.pi)) := by
  have hh := (g_im_atBot C a).sub_const (coefficient P a * Real.pi)
  rw [← sub_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
  simp [imaginary, angle_negative_ray hx]


/-- Exterior primitive values are fixed exactly by their limits at real infinity. -/
theorem imaginary_right {P : Parameters} (C : Curve P) (a : Fin 4) {x : ℝ}
    (hx : C.m₂ < x) : imaginary C a x = 0 := by
  have hconst {y : ℝ} (hy : C.m₂ < y) : imaginary C a y = imaginary C a x := by
    have hh := imaginary_pair_eq C 8 a (show y ∈ C.interval 8 from hy) (show x ∈ C.interval 8 from hx)
    simp only [Ends.sheet] at hh
    change imaginary C a y + imaginary C a y = imaginary C a x + imaginary C a x at hh
    linarith
  have ht : Tendsto (imaginary C a) atTop (𝓝 (imaginary C a x)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => imaginary C a x) atTop _).congr'
    filter_upwards [eventually_gt_atTop C.m₂] with y hy
    exact (hconst hy).symm
  exact tendsto_nhds_unique ht (imaginary_atTop C a)

theorem imaginary_left {P : Parameters} (C : Curve P) (a : Fin 4) {x : ℝ}
    (hx : x < C.uL) : imaginary C a x = (power a - coefficient P a) * Real.pi := by
  have hconst {y : ℝ} (hy : y < C.uL) : imaginary C a y = imaginary C a x := by
    have hh := imaginary_pair_eq C 0 a (show y ∈ C.interval 0 from hy) (show x ∈ C.interval 0 from hx)
    simp only [Ends.sheet] at hh
    change imaginary C a y + imaginary C a y = imaginary C a x + imaginary C a x at hh
    linarith
  have ht : Tendsto (imaginary C a) atBot (𝓝 (imaginary C a x)) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => imaginary C a x) atBot _).congr'
    filter_upwards [eventually_lt_atBot C.uL] with y hy
    exact (hconst hy).symm
  exact tendsto_nhds_unique ht (imaginary_atBot C a)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
