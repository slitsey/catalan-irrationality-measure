module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RealBranches

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

theorem hasDerivAt_realRoot {u : ℝ} (hu : 1 < u) :
    HasDerivAt realRoot (u / realRoot u) u := by
  have hp : 0 < u ^ 2 - 1 := by nlinarith
  have hs : Real.sqrt (u ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  unfold realRoot
  convert (((hasDerivAt_id u).pow 2).sub_const 1).sqrt (ne_of_gt hp) using 1 <;>
    dsimp only [Pi.pow_apply, id_eq] <;> norm_num <;> field_simp

theorem hasDerivAt_outerReal {u : ℝ} (hu : 1 < u) :
    HasDerivAt outerReal (outerReal u / realRoot u) u := by
  have hs : realRoot u ≠ 0 := (realRoot_pos hu).ne'
  convert (hasDerivAt_id u).add (hasDerivAt_realRoot hu) using 1
  · rfl
  · unfold outerReal
    field_simp
    ring

theorem hasDerivAt_innerReal {u : ℝ} (hu : 1 < u) :
    HasDerivAt innerReal (-innerReal u / realRoot u) u := by
  have hs : realRoot u ≠ 0 := (realRoot_pos hu).ne'
  convert (hasDerivAt_id u).sub (hasDerivAt_realRoot hu) using 1
  · rfl
  · unfold innerReal
    field_simp
    ring

theorem image_outerReal : outerReal '' Ioi (1 : ℝ) = Ioi (1 : ℝ) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact outerReal_gt_one hu
  · intro hz
    exact ⟨tau z, tau_gt_one (lt_trans zero_lt_one hz) (ne_of_gt hz), outerReal_tau hz⟩

theorem image_innerReal : innerReal '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact innerReal_mem hu
  · intro hz
    exact ⟨tau z, tau_gt_one hz.1 hz.2.ne, innerReal_tau hz⟩

theorem injOn_outerReal : Set.InjOn outerReal (Ioi (1 : ℝ)) := by
  intro a ha b hb heq
  calc
    a = tau (outerReal a) := (tau_outerReal ha).symm
    _ = tau (outerReal b) := congrArg tau heq
    _ = b := tau_outerReal hb

theorem injOn_innerReal : Set.InjOn innerReal (Ioi (1 : ℝ)) := by
  intro a ha b hb heq
  calc
    a = tau (innerReal a) := (tau_innerReal ha).symm
    _ = tau (innerReal b) := congrArg tau heq
    _ = b := tau_innerReal hb

theorem integral_outerReal (F : ℝ → ℂ) :
    (∫ z in Ioi (1 : ℝ), F z) =
      ∫ u in Ioi (1 : ℝ), (outerReal u / realRoot u) • F (outerReal u) := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_outerReal hu).hasDerivWithinAt) injOn_outerReal F
  rw [image_outerReal] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [abs_of_pos (div_pos (lt_trans zero_lt_one (outerReal_gt_one hu)) (realRoot_pos hu))]

theorem integral_innerReal (F : ℝ → ℂ) :
    (∫ z in Ioo (0 : ℝ) 1, F z) =
      ∫ u in Ioi (1 : ℝ), (innerReal u / realRoot u) • F (innerReal u) := by
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_innerReal hu).hasDerivWithinAt) injOn_innerReal F
  rw [image_innerReal] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [neg_div, abs_neg, abs_of_pos (div_pos (innerReal_mem hu).1 (realRoot_pos hu))]

#print axioms integral_outerReal
#print axioms integral_innerReal

end CatalanCore.Uniform.Decay.Machine.RH.Beta
