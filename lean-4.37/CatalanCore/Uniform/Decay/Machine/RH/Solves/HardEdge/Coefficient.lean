module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Boundary

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- The sign on the hard-edge row band fixes the analytic leading coefficient to be positive real. -/
theorem coefficient_positive {b : ℂ → ℂ} {d : ℝ → ℂ} {e : ℝ}
    (hb : ContinuousAt b (e : ℂ)) (hb0 : b e ≠ 0)
    (hL : ∀ᶠ x : ℝ in 𝓝[<] e, d x = 2 * b x * ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ))
    (hre : ∀ᶠ x : ℝ in 𝓝[<] e, (d x).re = 0)
    (him : ∀ᶠ x : ℝ in 𝓝[<] e, 0 < (d x).im) :
    ∃ a : ℝ, 0 < a ∧ b e = (a : ℂ) ∧
      ∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0 := by
  have haxis : ∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0 ∧ 0 < (b x).re := by
    filter_upwards [hL, hre, him, self_mem_nhdsWithin] with x hd hreal hpos hx
    have hp : ((x - e : ℝ) : ℂ) = -((e - x : ℝ) : ℂ) := by push_cast; ring
    rw [hp, SimpleEnd.negative_real_half_power (sub_pos.mpr hx).le] at hd
    have hrt : 0 < (e - x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx) _
    have hreal' := congrArg Complex.re hd
    have him' := congrArg Complex.im hd
    norm_num [Complex.mul_re, Complex.mul_im] at hreal' him'
    constructor
    · have hh : (b x).im * (e - x) ^ (1 / 2 : ℝ) = 0 := by nlinarith
      exact (mul_eq_zero.mp hh).resolve_right hrt.ne'
    · have hh : 0 < (b x).re * (e - x) ^ (1 / 2 : ℝ) := by nlinarith
      exact (mul_pos_iff_of_pos_right hrt).mp hh
  have ht : Tendsto (fun x : ℝ => b x) (𝓝[<] e) (𝓝 (b e)) :=
    hb.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hbi : (b e).im = 0 := by
    have hi := (Complex.continuous_im.tendsto (b e)).comp ht
    exact le_antisymm (le_of_tendsto hi (haxis.mono fun x hx => hx.1.le))
      (ge_of_tendsto hi (haxis.mono fun x hx => hx.1.ge))
  have hbr : 0 ≤ (b e).re := by
    have hr := (Complex.continuous_re.tendsto (b e)).comp ht
    exact ge_of_tendsto hr (haxis.mono fun x hx => hx.2.le)
  have hbrpos : 0 < (b e).re := by
    by_contra h
    apply hb0
    exact Complex.ext (le_antisymm (le_of_not_gt h) hbr) hbi
  refine ⟨(b e).re, hbrpos, ?_, haxis.mono fun x hx => hx.1⟩
  exact Complex.ext (by simp) (by simpa using hbi)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

