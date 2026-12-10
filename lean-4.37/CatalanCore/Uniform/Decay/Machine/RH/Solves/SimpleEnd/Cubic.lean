module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

theorem cubic_coordinate_with_deriv {h : ℂ → ℂ} {e c : ℂ}
    (hh : AnalyticAt ℂ h e) (hh0 : h e ≠ 0)
    (hc3 : c ^ 3 = (9 / 4 : ℂ) * h e ^ 2) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e = c ∧
      (∀ z, f z = c * (z - e) * exp ((2 / 3 : ℂ) * log (h z / h e))) ∧
      ∀ᶠ z in 𝓝 e, (4 / 9 : ℂ) * f z ^ 3 = (z - e) ^ 3 * h z ^ 2 := by
  let u : ℂ → ℂ := fun z => h z / h e
  let q : ℂ → ℂ := fun z => exp ((2 / 3 : ℂ) * log (u z))
  let f : ℂ → ℂ := fun z => c * (z - e) * q z
  have hu : AnalyticAt ℂ u e := hh.div_const
  have hue : u e = 1 := div_self hh0
  have hq : AnalyticAt ℂ q e := (analyticAt_const.mul (hu.clog (by rw [hue]; simp))).cexp
  have hqe : q e = 1 := by simp [q, hue]
  have hf : AnalyticAt ℂ f e := by
    exact ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul hq)
  have hfe : f e = 0 := by simp [f]
  have hdf : deriv f e = c := by
    have hd := (((hasDerivAt_id e).sub_const e).const_mul c).mul hq.differentiableAt.hasDerivAt
    have hd' : HasDerivAt f c e := by
      dsimp only [f]
      simpa only [Pi.mul_def, id_eq, hqe, mul_one, sub_self, mul_zero, zero_mul, zero_add, add_zero] using hd
    exact hd'.deriv
  have hu0 : ∀ᶠ z in 𝓝 e, u z ≠ 0 :=
    hu.continuousAt.eventually_ne (by rw [hue]; norm_num)
  refine ⟨f, hf, hfe, hdf, (fun z => rfl), ?_⟩
  filter_upwards [hu0] with z hz
  have hq3 : q z ^ 3 = u z ^ 2 := by
    dsimp only [q]
    rw [← Complex.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat]
    have he : (3 : ℂ) * ((2 / 3 : ℂ) * log (u z)) = 2 * log (u z) := by ring
    rw [he, show 2 * log (u z) = log (u z) + log (u z) by ring,
      Complex.exp_add, Complex.exp_log hz]
    ring
  dsimp only [f]
  rw [mul_pow, mul_pow, hc3, hq3]
  dsimp only [u]
  field_simp
  <;> ring

theorem analytic_cubic_coordinate {h : ℂ → ℂ} {e : ℂ}
    (hh : AnalyticAt ℂ h e) (hh0 : h e ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 e, (4 / 9 : ℂ) * f z ^ 3 = (z - e) ^ 3 * h z ^ 2 := by
  let c : ℂ := exp ((2 / 3 : ℂ) * log ((3 / 2 : ℂ) * h e))
  have hc0 : c ≠ 0 := exp_ne_zero _
  have hbase : (3 / 2 : ℂ) * h e ≠ 0 := mul_ne_zero (by norm_num) hh0
  have hc3 : c ^ 3 = (9 / 4 : ℂ) * h e ^ 2 := by
    dsimp only [c]
    rw [← Complex.exp_natCast_mul]
    norm_num only [Nat.cast_ofNat]
    have he : (3 : ℂ) * ((2 / 3 : ℂ) * log ((3 / 2 : ℂ) * h e)) =
        2 * log ((3 / 2 : ℂ) * h e) := by ring
    rw [he, show 2 * log ((3 / 2 : ℂ) * h e) =
      log ((3 / 2 : ℂ) * h e) + log ((3 / 2 : ℂ) * h e) by ring,
      Complex.exp_add, Complex.exp_log hbase]
    ring
  obtain ⟨f, hf, hfe, hdf, _, heq⟩ := cubic_coordinate_with_deriv hh hh0 hc3
  refine ⟨f, hf, hfe, ?_, heq⟩
  rw [hdf]
  exact hc0

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
