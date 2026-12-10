module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Coefficient
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.MeetLinear

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- Positive imaginary part on the left row band selects the positive hard-edge coefficient. -/
theorem hard_meet_positive {y y' : ℂ → ℂ} {e : ℝ}
    (hm : MeetAt (-1 / 2) e y y')
    (hband : ∀ᶠ x : ℝ in 𝓝[<] e, star (y x) = y' x ∧ 0 < (y' x).im) :
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a e ∧ AnalyticAt ℂ b e ∧
      (b e).im = 0 ∧ 0 < (b e).re ∧
      (∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0) ∧
      ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im →
        y z = a z + b z * (z - e) ^ (-1 / 2 : ℂ) ∧
        y' z = a z - b z * (z - e) ^ (-1 / 2 : ℂ) := by
  obtain ⟨a, b, ha, hb, hb0, he⟩ := hm
  let d : ℝ → ℂ := fun x => ((x - e : ℝ) : ℂ) * (y x - y' x)
  have hmeet := (SimpleEnd.real_punctured_tendsto e (S := Iio e) (fun x hx => ne_of_lt hx)).eventually he
  have hL : ∀ᶠ x : ℝ in 𝓝[<] e, d x = 2 * b x * ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    filter_upwards [hmeet, self_mem_nhdsWithin] with x hx hxe
    obtain ⟨hy, hy'⟩ := hx (by simp)
    have h0 : ((x - e : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hxe))
    have hp : ((x - e : ℝ) : ℂ) * ((x - e : ℝ) : ℂ) ^ (-1 / 2 : ℂ) =
        ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
      calc
        _ = ((x - e : ℝ) : ℂ) ^ ((1 : ℂ) + (-1 / 2 : ℂ)) := by
          rw [Complex.cpow_add _ _ h0, Complex.cpow_one]
        _ = _ := by congr 1; norm_num
    calc
      d x = 2 * b x * (((x - e : ℝ) : ℂ) * ((x - e : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) := by
        dsimp [d]
        rw [hy, hy']
        push_cast
        ring
      _ = _ := by rw [hp]
  have hsign : ∀ᶠ x : ℝ in 𝓝[<] e, (d x).re = 0 ∧ 0 < (d x).im := by
    filter_upwards [hband, self_mem_nhdsWithin] with x hx hxe
    have hr : (y x).re = (y' x).re := by simpa [Complex.star_def] using congrArg Complex.re hx.1
    have hi : -(y x).im = (y' x).im := by simpa [Complex.star_def] using congrArg Complex.im hx.1
    constructor
    · simp [d, Complex.mul_re, hr]
    · have hneg : (y x).im - (y' x).im < 0 := by linarith [hx.2]
      simpa [d, Complex.mul_im] using mul_pos_of_neg_of_neg (sub_neg.mpr hxe) hneg
  obtain ⟨c, hc, hbc, htrace⟩ := coefficient_positive hb.continuousAt hb0 hL
    (hsign.mono fun x hx => hx.1) (hsign.mono fun x hx => hx.2)
  refine ⟨a, b, ha, hb, ?_, ?_, htrace, he⟩
  · rw [hbc]; simp
  · rw [hbc]; simpa using hc

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge



