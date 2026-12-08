module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ClosedPhase

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem projection_real_implies_real (ξ : ℝ) {η : ℝ} (hη : 0 < η) {w : ℂ}
    (hw : (projection ξ η w).im = 0) : w.im = 0 := by
  rw [projection_im] at hw
  have he : w.im+w.im/Complex.normSq w = 0 :=
    (mul_eq_zero.mp hw).resolve_left (ne_of_gt (half_pos hη))
  have hf : w.im*(1+(Complex.normSq w)⁻¹) = 0 := by
    simpa only [mul_add,mul_one,div_eq_mul_inv] using he
  have hp : 0 < 1+(Complex.normSq w)⁻¹ := by
    have hh := inv_nonneg.mpr (Complex.normSq_nonneg w)
    linarith
  exact (mul_eq_zero.mp hf).resolve_right (ne_of_gt hp)

theorem realProjection_injective_pos (d : Data) (hη : 0 < d.η) :
    InjOn d.realProjection (Ioi (0 : ℝ)) := by
  intro a ha b hb he
  have he' : a-a⁻¹ = b-b⁻¹ := by
    have hh : d.ξ+d.η/2*(a-a⁻¹) = d.ξ+d.η/2*(b-b⁻¹) := he
    exact mul_left_cancel₀ (ne_of_gt (half_pos hη)) (add_left_cancel hh)
  have hab : (a-b)*(a*b+1) = 0 := by
    field_simp [ne_of_gt ha,ne_of_gt hb] at he'
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right (ne_of_gt (by nlinarith [mul_pos ha hb])))

theorem quarterLift_axis_raw (d : Data) (h : d.Admissible) {j : ℝ} (hj : 0 < j) :
    ∀ᶠ u in 𝓝 (0 : ℂ), (u^2).im = 0 →
      quarterLift d j u = (rawLift d (d.realProjection j+(u^2).re) : ℂ) := by
  have hpos : ∀ᶠ u in 𝓝 (0 : ℂ), 0 < (quarterLift d j u).re := by
    have hc := Complex.continuous_re.continuousAt.comp (quarterLift_analytic d h j).continuousAt
    have hp : 0 < (quarterLift d j 0).re := by rw [quarterLift_zero d h j,Complex.ofReal_re]; exact hj
    exact hc.eventually (Ioi_mem_nhds hp)
  filter_upwards [hpos] with u hu hui
  have hproj := quarterLift_projection d h hj.ne' u
  have him : (quarterLift d j u).im = 0 := by
    apply projection_real_implies_real d.ξ h.η_pos
    change (d.z (quarterLift d j u)).im = 0
    rw [hproj,Data.z_ofReal,Complex.add_im,Complex.ofReal_im,hui,zero_add]
  have hreal : ((quarterLift d j u).re : ℂ) = quarterLift d j u := by
    apply Complex.ext <;> simp [him]
  have hx : d.realProjection (quarterLift d j u).re = d.realProjection j+(u^2).re := by
    have hh := congrArg Complex.re hproj
    rw [← hreal,Data.z_ofReal,Data.z_ofReal,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at hh
    exact hh
  have heq := realProjection_injective_pos d h.η_pos hu
    (rawLift_pos d h.η_pos (d.realProjection j+(u^2).re))
    (hx.trans (rawLift_projection d h.η_pos _).symm)
  rw [← hreal,heq]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
