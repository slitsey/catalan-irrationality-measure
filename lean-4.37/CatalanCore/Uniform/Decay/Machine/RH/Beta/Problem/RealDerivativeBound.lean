module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Set

theorem lipschitzOnWith_of_hasDerivAt_Ico {f f' : ℝ → ℂ} {a b : ℝ} {L : NNReal}
    (hf : ContinuousOn f (Icc a b)) (hdf : ∀ x ∈ Ico a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ L) : LipschitzOnWith L f (Icc a b) := by
  have hpair : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ‖f y - f x‖ ≤ (L : ℝ) * (y - x) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := by
      intro s hs
      exact ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
    have hsub' : Ico x y ⊆ Ico a b := by
      intro s hs
      exact ⟨hx.1.trans hs.1, hs.2.trans_le hy.2⟩
    exact norm_image_sub_le_of_norm_deriv_right_le_segment (hf.mono hsub)
      (fun s hs => (hdf s (hsub' hs)).hasDerivWithinAt)
      (fun s hs => hbound s (hsub' hs)) y ⟨hxy, le_rfl⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxy : x ≤ y
  · calc
      dist (f x) (f y) = ‖f y - f x‖ := by rw [dist_comm, dist_eq_norm]
      _ ≤ (L : ℝ) * (y - x) := hpair x hx y hy hxy
      _ = (L : ℝ) * dist x y := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · have hyx : y ≤ x := (lt_of_not_ge hxy).le
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hpair y hy x hx hyx

#print axioms lipschitzOnWith_of_hasDerivAt_Ico

end CatalanCore.Uniform.Decay.Machine.RH.Beta
