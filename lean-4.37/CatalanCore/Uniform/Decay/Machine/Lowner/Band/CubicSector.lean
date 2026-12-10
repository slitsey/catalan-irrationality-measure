module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterNormal
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.CubicAnalytic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric

theorem cube_injective_sector : InjOn (fun z : ℂ => z^3)
    {z | -(Real.pi/3) < z.arg ∧ z.arg < Real.pi/3} := by
  intro a ha b hb he
  change a^3 = b^3 at he
  have hA := Complex.pow_cpow_nat_inv (n := 3) ha.1 ha.2.le
  have hB := Complex.pow_cpow_nat_inv (n := 3) hb.1 hb.2.le
  rw [he,hB] at hA
  exact hA.symm

theorem quarter_arg_bounds {u : ℂ} (hu : u ∈ quarter) : 0 < u.arg ∧ u.arg < Real.pi/2 := by
  have hnonneg := Complex.arg_nonneg_iff.mpr hu.2.le
  have hneq : u.arg ≠ 0 := by
    intro hh
    exact hu.2.ne' (Complex.arg_eq_zero_iff.mp hh).2
  exact ⟨lt_of_le_of_ne hnonneg (Ne.symm hneq),Complex.arg_lt_pi_div_two_iff.mpr (.inl hu.1)⟩

theorem analytic_quarter_sector {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ u in 𝓝[quarter] (0 : ℂ),
      -(Real.pi/3) < (c*φ u).arg ∧ (c*φ u).arg < Real.pi/3 := by
  have ho := hφ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hφ0 hd
  obtain ⟨g,hg,hg0,hfg⟩ := hφ.analyticOrderAt_eq_natCast.mp ho
  let a : ℂ := Complex.exp ((-(Real.pi/4) : ℝ)*I)
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have harg : a.arg = -(Real.pi/4) := by
    change (Complex.exp ((-(Real.pi/4) : ℝ)*I)).arg = _
    rw [← Complex.log_im,Complex.log_exp]
    · simp
    · simp only [Complex.mul_I_im,Complex.ofReal_re]; linarith [Real.pi_pos]
    · simp only [Complex.mul_I_im,Complex.ofReal_re]; linarith [Real.pi_pos]
  have has : a ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨by rw [harg]; linarith [Real.pi_pos],ha0⟩
  let c : ℂ := a/g 0
  have hc : c ≠ 0 := div_ne_zero ha0 hg0
  have hc0 : c*g 0 = a := div_mul_cancel₀ _ hg0
  have hag : Tendsto (fun u => (c*g u).arg) (𝓝 (0 : ℂ)) (𝓝 (-(Real.pi/4))) := by
    have hh := (Complex.continuousAt_arg has).tendsto.comp
      (show Tendsto (fun u => c*g u) (𝓝 (0 : ℂ)) (𝓝 a) by
        have hh : Tendsto (fun u => c*g u) (𝓝 (0 : ℂ)) (𝓝 (c*g 0)) :=
          (continuousAt_const.mul hg.continuousAt).tendsto
        rwa [hc0] at hh)
    simpa only [harg,Function.comp_def] using hh
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ),
      -(Real.pi/3) < (c*g u).arg ∧ (c*g u).arg < -(Real.pi/6) :=
    hag.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hgn : ∀ᶠ u in 𝓝 (0 : ℂ), g u ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨c,hc,?_⟩
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,hgn.filter_mono nhdsWithin_le_nhds,
    hfg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hgu hfu huq
  have hua := quarter_arg_bounds huq
  have hu0 : u ≠ 0 := by intro hh; simpa [hh,quarter] using huq
  have he : c*φ u = u*(c*g u) := by
    rw [hfu]
    simp only [sub_zero,pow_one,smul_eq_mul]
    ring
  rw [he,Complex.arg_mul hu0 (mul_ne_zero hc hgu) ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩]
  constructor <;> linarith

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
