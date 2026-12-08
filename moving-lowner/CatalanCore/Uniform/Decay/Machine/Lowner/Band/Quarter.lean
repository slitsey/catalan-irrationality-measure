module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.BoundaryCoordinate

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

def quarter : Set ℂ := {u | 0 < u.re ∧ 0 < u.im}

theorem quarter_open : IsOpen quarter :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem quarter_convex : Convex ℝ quarter :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)

theorem zero_mem_closure_quarter : (0 : ℂ) ∈ closure quarter := by
  rw [Metric.mem_closure_iff]
  intro r hr
  let u : ℂ := ((r/4 : ℝ) : ℂ)+((r/4 : ℝ) : ℂ)*I
  refine ⟨u,?_,?_⟩
  · constructor <;> simpa only [u,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,I_re,I_im,mul_zero,zero_mul,sub_zero,mul_one,add_zero,zero_add] using div_pos hr (by norm_num : (0 : ℝ) < 4)
  · rw [dist_zero_left]
    have hn := norm_add_le ((r/4 : ℝ) : ℂ) (((r/4 : ℝ) : ℂ)*I)
    simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,
      abs_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 4))] at hn
    exact hn.trans_lt (by linarith)

theorem quarter_square_upper {u : ℂ} (hu : u ∈ quarter) : 0 < (u^2).im := by
  simp only [pow_two,Complex.mul_im]
  nlinarith [mul_pos hu.1 hu.2]

theorem quarter_sqrt_square {u : ℂ} (hu : u ∈ quarter) : Complex.sqrt (u^2) = u := by
  have hn : ‖u^2‖ = u.re^2+u.im^2 := by
    rw [norm_pow,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hr : (u^2).re = u.re^2-u.im^2 := by simp only [pow_two,Complex.mul_re]
  have hp : (‖u^2‖+(u^2).re)/2 = u.re^2 := by rw [hn,hr]; ring
  have hm : (‖u^2‖-(u^2).re)/2 = u.im^2 := by rw [hn,hr]; ring
  rw [Complex.sqrt_eq_real_add_ite,if_pos (quarter_square_upper hu).le,hp,hm,
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_pos hu.1,abs_of_pos hu.2]
  simpa only [one_mul] using Complex.re_add_im u

noncomputable def quarterLift (d : Data) (j : ℝ) (u : ℂ) : ℂ :=
  localBaseInverse d j (d.z j+u^2)

theorem quarterLift_zero (d : Data) (h : d.Admissible) (j : ℝ) : quarterLift d j 0 = (j : ℂ) := by
  simp only [quarterLift,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,localBaseInverse_at_real d h j]

theorem quarterLift_analytic (d : Data) (h : d.Admissible) (j : ℝ) :
    AnalyticAt ℂ (quarterLift d j) 0 := by
  have ha : AnalyticAt ℂ (localBaseInverse d j) (d.z j+(0 : ℂ)^2) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] using localBaseInverse_analytic d h j
  have hu : AnalyticAt ℂ (fun u : ℂ => d.z j+u^2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact AnalyticAt.comp (f := fun u : ℂ => d.z j+u^2) ha hu

theorem quarterLift_projection (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) (u : ℂ) :
    d.z (quarterLift d j u) = d.z j+u^2 := localBaseInverse_projection d h hj _

theorem quarterLift_mem_upper (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    {u : ℂ} (hu : u ∈ quarter) : quarterLift d j u ∈ upper := by
  apply localBaseInverse_mem_upper d h hj
  change 0 < (d.z (j : ℂ)+u^2).im
  rw [Data.z_ofReal,Complex.add_im,Complex.ofReal_im,zero_add]
  exact quarter_square_upper hu

theorem quarterLift_tendsto_upper (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    Tendsto (quarterLift d j) (𝓝[quarter] (0 : ℂ)) (𝓝[upper] (j : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hh := (quarterLift_analytic d h j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := quarter))
    simpa only [quarterLift_zero d h j] using hh
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact quarterLift_mem_upper d h hj hu

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
