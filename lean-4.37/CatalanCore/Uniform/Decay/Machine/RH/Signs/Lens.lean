module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Join
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Lift
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Ray

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Complex
open CatalanMeasure.Parametric
namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The negative ray at the branch point extends to a far-left lens path. -/
theorem exists_lens_path (hP : Admissible P) :
    ∃ (xL : ℝ) (γ : ℝ → ℂ) (r : ℝ), xL < C.uL ∧ 0 < r ∧
      (∀ x ≤ xL, C.lensPhase x < -1) ∧ Continuous γ ∧
      γ 1 = xL ∧
      (∀ s ∈ Icc (0 : ℝ) r, γ s = C.cb + s * Complex.exp (Real.pi / 3 * I)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, 0 < (γ s).im) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, C.lensPhase (γ s) < 0 := by
  obtain ⟨ρ, hρ, hray⟩ := C.exists_negative_lens_ray
  obtain ⟨xL, hxL, htail⟩ := C.exists_left_tail hP (-1)
  let r : ℝ := min ρ (1 / 2)
  have hr : 0 < r := lt_min hρ (by norm_num)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let v : ℂ := Complex.exp (Real.pi / 3 * I)
  have hv : 0 < v.im := by
    dsimp [v]
    rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    positivity
  have hrayim (s : ℝ) (hs : 0 < s) : 0 < ((C.cb : ℂ) + s * v).im := by
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_add] using mul_pos hs hv
  have hp : 0 ≤ ((C.cb : ℂ) + r * v).im ∧ C.lensPhase (C.cb + r * v) < 0 :=
    ⟨(hrayim r hr).le, hray r ⟨hr, hrρ⟩⟩
  have hq : 0 ≤ (xL : ℂ).im ∧ C.lensPhase xL < 0 :=
    ⟨by simp, lt_trans (htail xL le_rfl) (by norm_num)⟩
  obtain ⟨δ, hδ, hδ0, hδ1, hδneg, hδup⟩ :=
    exists_openUpper_path C.continuousOn_lensPhase (C.negative_closedUpper_joined hP hp hq)
  let τ : ℝ → ℝ := fun s => (s - r) / (1 - r)
  have hτ : Continuous τ := by dsimp [τ]; fun_prop
  have hτr : τ r = 0 := by simp [τ]
  have hτ1 : τ 1 = 1 := by dsimp [τ]; exact div_self (sub_ne_zero.mpr hr1.ne')
  let γ : ℝ → ℂ := fun s => if s ≤ r then C.cb + s * v else δ (τ s)
  have hγc : Continuous γ := by
    apply Continuous.if_le (by fun_prop) (hδ.comp hτ) continuous_id continuous_const
    intro s hs
    change s = r at hs
    subst s
    simp only [Function.comp_apply, hτr, hδ0]
  have hτrange (s : ℝ) (hsr : r < s) (hs1 : s ≤ 1) : τ s ∈ Ioc (0 : ℝ) 1 := by
    dsimp [τ]
    exact ⟨div_pos (sub_pos.mpr hsr) (sub_pos.mpr hr1),
      (div_le_one (sub_pos.mpr hr1)).mpr (sub_le_sub_right hs1 r)⟩
  refine ⟨xL, γ, r, hxL, hr, htail, hγc, ?_, ?_, ?_, ?_⟩
  · simp only [γ, if_neg (not_le.mpr hr1), hτ1, hδ1]
  · intro s hs
    simp only [γ, if_pos hs.2]
    rfl
  · intro s hs
    dsimp only [γ]
    split_ifs with hsr
    · exact hrayim s hs.1
    · apply hδup
      have ht := hτrange s (lt_of_not_ge hsr) hs.2.le
      exact ⟨ht.1, (div_lt_one (sub_pos.mpr hr1)).mpr (sub_lt_sub_right hs.2 r)⟩
  · intro s hs
    dsimp only [γ]
    split_ifs with hsr
    · exact hray s ⟨hs.1, hsr.trans hrρ⟩
    · exact hδneg _ ⟨(hτrange s (lt_of_not_ge hsr) hs.2).1.le,
        (hτrange s (lt_of_not_ge hsr) hs.2).2⟩

#print axioms exists_lens_path
end Curve
end CatalanCore.Uniform.Decay.Machine.RH

