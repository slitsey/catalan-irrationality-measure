module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterNormal
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux

theorem sqrt_mem_quarter {z : ℂ} (hz : 0 < z.im) : Complex.sqrt z ∈ quarter := by
  have hn := Complex.abs_re_lt_norm.mpr hz.ne'
  have hp : 0 < (‖z‖+z.re)/2 := by linarith [neg_abs_le z.re]
  have hm : 0 < (‖z‖-z.re)/2 := by linarith [le_abs_self z.re]
  rw [Complex.sqrt_eq_real_add_ite,if_pos hz.le]
  constructor
  · simpa using Real.sqrt_pos.mpr hp
  · simpa using Real.sqrt_pos.mpr hm

theorem analytic_right_inverse_germ {f g : ℂ → ℂ} {j : ℂ}
    (hf : AnalyticAt ℂ f j) (hd : deriv f j ≠ 0) (hg : ContinuousAt g (f j))
    (hg0 : g (f j) = j) (hfg : ∀ z, f (g z) = z) :
    (fun w => g (f w)) =ᶠ[𝓝 j] id := by
  let q := hf.hasStrictDerivAt.localInverse f (deriv f j) j hd
  have hleft : ∀ᶠ w in 𝓝 j, q (f w) = w := hf.hasStrictDerivAt.eventually_left_inverse hd
  have ht : Tendsto (fun w => g (f w)) (𝓝 j) (𝓝 j) := by
    simpa only [hg0,Function.comp_def] using (hg.tendsto.comp hf.continuousAt.tendsto)
  filter_upwards [hleft,ht.eventually hleft] with w hw hgw
  change g (f w) = w
  rw [hfg] at hgw
  exact hgw.symm.trans hw

theorem localBaseInverse_left_germ (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    (fun w => localBaseInverse d j (d.z w)) =ᶠ[𝓝 (j : ℂ)] id := by
  apply analytic_right_inverse_germ (projection_analytic_real d hj)
  · rw [(projection_hasDerivAt_real d hj).deriv]
    exact zPrime_real_ne_zero h.η_pos
  · exact (localBaseInverse_analytic d h j).continuousAt
  · exact localBaseInverse_at_real d h j
  · exact localBaseInverse_projection d h hj

noncomputable def quarterCoordinate (d : Data) (j : ℝ) (w : ℂ) : ℂ :=
  Complex.sqrt (d.z w-d.z j)

theorem quarterCoordinate_mem (d : Data) (h : d.Admissible) (j : ℝ) {w : ℂ} (hw : w ∈ upper) :
    quarterCoordinate d j w ∈ quarter := by
  apply sqrt_mem_quarter
  have hh := projection_mem_upper d.ξ h.η_pos hw
  change 0 < (d.z w).im at hh
  simpa only [Data.z_ofReal,Complex.sub_im,Complex.ofReal_im,sub_zero] using hh

theorem quarterCoordinate_tendsto (d : Data) {j : ℝ} (hj : j ≠ 0) :
    Tendsto (quarterCoordinate d j) (𝓝 (j : ℂ)) (𝓝 (0 : ℂ)) := by
  change Tendsto (fun w : ℂ => Complex.sqrt (d.z w-d.z (j : ℂ))) (𝓝 (j : ℂ)) (𝓝 (0 : ℂ))
  have hinner : ContinuousAt (fun w : ℂ => d.z w-d.z j) (j : ℂ) :=
    (projection_analytic_real d hj).continuousAt.sub continuousAt_const
  have hs : ContinuousAt Complex.sqrt (d.z (j : ℂ)-d.z j) := by
    rw [sub_self]
    exact Complex.continuousAt_sqrt (.inl (by simp))
  have hc := ContinuousAt.comp (f := fun w : ℂ => d.z w-d.z j) hs hinner
  simpa only [Function.comp_def,sub_self,Complex.sqrt_zero] using hc.tendsto

theorem quarterLift_coordinate_germ (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0) :
    (fun w => quarterLift d j (quarterCoordinate d j w)) =ᶠ[𝓝 (j : ℂ)] id := by
  have hs : ∀ w : ℂ, (quarterCoordinate d j w)^2 = d.z w-d.z j := by
    intro w
    simpa only [quarterCoordinate,Complex.sqrt,Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow (d.z w-d.z j) (by decide : (2 : ℕ) ≠ 0)
  have heq : (fun w => quarterLift d j (quarterCoordinate d j w)) =
      (fun w => localBaseInverse d j (d.z w)) := by
    funext w
    simp only [quarterLift,hs,add_sub_cancel]
  rw [heq]
  exact localBaseInverse_left_germ d h hj

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
