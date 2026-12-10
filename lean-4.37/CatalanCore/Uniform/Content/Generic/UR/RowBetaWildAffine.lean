module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset GaussField

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

/-- The affine expression through its constant and unit evaluations. -/
def betaWildAffine (a b : ℚ_[p]) : GaussK p Unit :=
  algebraMap ℚ_[p] (GaussK p Unit) a +
    betaGaussX p * algebraMap ℚ_[p] (GaussK p Unit) (b-a)

theorem betaWildAffine_sum {I : Type*} (s : Finset I) (a b : I → ℚ_[p]) :
    betaWildAffine (∑ i ∈ s, a i) (∑ i ∈ s, b i) =
      ∑ i ∈ s, betaWildAffine (a i) (b i) := by
  simp only [betaWildAffine,map_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_sub]

theorem betaWildAffine_mul_left (c a b : ℚ_[p]) :
    betaWildAffine (c*a) (c*b) = algebraMap ℚ_[p] (GaussK p Unit) c * betaWildAffine a b := by
  simp only [betaWildAffine,map_mul,map_sub]
  ring

theorem betaWildAffine_same (a : ℚ_[p]) :
    betaWildAffine a a = algebraMap ℚ_[p] (GaussK p Unit) a := by simp [betaWildAffine]

private theorem betaGaussNorm_X_le :
    gaussNormFn p Unit (betaGaussX p) ≤ 1 := by
  rw [gaussNormFn_def]
  split_ifs with hz
  · norm_num
  · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (gaussVal_ne_top p Unit hz)
    rw [← ht]
    have hv := betaGaussX_nonneg p
    rw [← ht] at hv
    have ht₀ : 0 ≤ t := WithTop.coe_le_coe.mp hv
    have hₚ : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
    simpa using zpow_le_zpow_right₀ hₚ (show -t ≤ 0 by omega)

/-- The affine scalar at the Gauss point retains the larger of
the two local norm bounds used by the selector argument. -/
theorem betaWildAffine_norm_le {a b : ℚ_[p]} {L : ℝ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) :
    gaussNormFn p Unit (betaWildAffine a b) ≤ L := by
  have hba : ‖b-a‖ ≤ L := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb (by simpa only [norm_neg] using ha))
  unfold betaWildAffine
  apply (gaussNormFn_ultra _ _ _ _).trans
  rw [gaussNormFn_algebraMap,gaussNormFn_mul,gaussNormFn_algebraMap]
  refine max_le ha ?_
  exact (mul_le_mul_of_nonneg_right betaGaussNorm_X_le (norm_nonneg _)).trans (by simpa using hba)

theorem betaGaussNorm_sum_le {I : Type*} (s : Finset I) (F : I → GaussK p Unit) {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ i ∈ s, gaussNormFn p Unit (F i) ≤ L) :
    gaussNormFn p Unit (∑ i ∈ s, F i) ≤ L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa [gaussNormFn_def] using hL
  | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (gaussNormFn_ultra p Unit _ _).trans
        (max_le (hF _ (mem_insert_self _ _)) (ih fun j hj => hF j (mem_insert_of_mem hj)))

theorem betaGaussNorm_prod {I : Type*} (s : Finset I) (F : I → GaussK p Unit) :
    gaussNormFn p Unit (∏ i ∈ s, F i) = ∏ i ∈ s, gaussNormFn p Unit (F i) :=
  (gaussAbs p Unit).map_prod F s

end

end CatalanCore.Uniform.Content.Generic.UR
