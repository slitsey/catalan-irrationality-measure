module

public import Mathlib

@[expose] public section

open Filter Metric Set Topology Function

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The value at infinity fills the puncture in inverse coordinates. -/
noncomputable def inftyExtension (f : ℂ → E) (a : E) : ℂ → E :=
  Function.update (fun w => f w⁻¹) 0 a

@[simp] theorem inftyExtension_zero (f : ℂ → E) (a : E) :
    inftyExtension f a 0 = a := by simp [inftyExtension]

theorem inftyExtension_eq {f : ℂ → E} {a : E} {w : ℂ} (hw : w ≠ 0) :
    inftyExtension f a w = f w⁻¹ := by simp [inftyExtension, hw]

theorem inftyExtension_continuousAt {f : ℂ → E} {a : E}
    (ha : Tendsto f (Bornology.cobounded ℂ) (𝓝 a)) :
    ContinuousAt (inftyExtension f a) 0 := by
  exact continuousAt_update_same.mpr (ha.comp tendsto_inv₀_nhdsNE_zero)

theorem inftyExtension_differentiableOn {f : ℂ → E} {a : E} {U : Set ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (ha : Tendsto f (Bornology.cobounded ℂ) (𝓝 a))
    (hU : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → w⁻¹ ∈ U) :
    DifferentiableOn ℂ (inftyExtension f a) (ball 0 r) := by
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) hr)).mp
  refine ⟨?_, inftyExtension_continuousAt ha⟩
  have hinv : DifferentiableOn ℂ (fun w : ℂ => w⁻¹) (ball 0 r \ {0}) :=
    fun w hw => (differentiableAt_inv hw.2).differentiableWithinAt
  have hcomp := hf.comp hinv (fun w hw => hU w hw.1 hw.2)
  exact hcomp.congr (fun w hw => inftyExtension_eq hw.2)

/-- Schwarz's lemma gives a common decay estimate at infinity from a common norm bound. -/
theorem norm_sub_le_at_infty {f : ℂ → E} {a : E} {U : Set ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (ha : Tendsto f (Bornology.cobounded ℂ) (𝓝 a))
    (hU : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → w⁻¹ ∈ U)
    (hM : ∀ w ∈ ball (0 : ℂ) r, ‖inftyExtension f a w - a‖ ≤ M)
    {z : ℂ} (hz : z ≠ 0) (hzr : ‖z⁻¹‖ < r) :
    ‖f z - a‖ ≤ M / r * ‖z‖⁻¹ := by
  have hd := inftyExtension_differentiableOn hr hf ha hU
  have hmaps : MapsTo (inftyExtension f a) (ball 0 r)
      (closedBall (inftyExtension f a 0) M) := by
    intro w hw
    simpa [mem_closedBall, dist_eq_norm] using hM w hw
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps
    (show z⁻¹ ∈ ball (0 : ℂ) r by simpa [mem_ball, dist_eq_norm] using hzr)
  simpa [inftyExtension_eq (inv_ne_zero hz), dist_eq_norm, norm_inv] using hs

/-- An exterior neighborhood becomes a punctured ball after inversion. -/
theorem exists_infty_radius {U : Set ℂ} (hU : U ∈ Bornology.cobounded ℂ) :
    ∃ r > 0, ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → w⁻¹ ∈ U := by
  have he := tendsto_inv₀_nhdsNE_zero.eventually hU
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  exact ⟨r, hr, fun w hw hne => h (mem_ball.mp hw) hne⟩

/-- A global chart bound also bounds the value at infinity. -/
theorem norm_infty_le {f : ℂ → E} {a : E} {U : Set ℂ} {A : ℝ}
    (ha : Tendsto f (Bornology.cobounded ℂ) (𝓝 a))
    (hU : U ∈ Bornology.cobounded ℂ) (hA : ∀ z ∈ U, ‖f z‖ ≤ A) : ‖a‖ ≤ A := by
  apply le_of_tendsto ha.norm
  filter_upwards [hU] with z hz
  exact hA z hz

/-- Local limits of a uniformly bounded holomorphic family preserve its infinity values. -/
theorem tendsto_infty_of_locallyUniform {U : Set ℂ} (hU : U ∈ Bornology.cobounded ℂ)
    {f : ℕ → ℂ → E} {g : ℂ → E} {a : ℕ → E} {b : E} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinfty : ∀ n, Tendsto (f n) (Bornology.cobounded ℂ) (𝓝 (a n)))
    (hbound : ∀ n z, z ∈ U → ‖f n z‖ ≤ A)
    (hg : TendstoLocallyUniformlyOn f g atTop U) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto g (Bornology.cobounded ℂ) (𝓝 b) := by
  obtain ⟨r, hr, hrU⟩ := exists_infty_radius hU
  have hnorma : ∀ n, ‖a n‖ ≤ A := fun n => norm_infty_le (hinfty n) hU (hbound n)
  have hest (n : ℕ) {z : ℂ} (hz : z ≠ 0) (hzr : ‖z⁻¹‖ < r) :
      ‖f n z - a n‖ ≤ (2 * A) / r * ‖z‖⁻¹ := by
    apply norm_sub_le_at_infty hr (hf n) (hinfty n) hrU _ hz hzr
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      simp only [inftyExtension_zero, sub_self, norm_zero]
      positivity
    · rw [inftyExtension_eq hw0]
      exact (norm_sub_le _ _).trans (by linarith [hbound n w⁻¹ (hrU w hw hw0), hnorma n])
  have hinvnorm : Tendsto (fun z : ℂ => ‖z⁻¹‖) (Bornology.cobounded ℂ) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).norm
  have hne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    change ({0} : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ
    exact isCompact_singleton.isBounded
  have htail : ∀ᶠ z in Bornology.cobounded ℂ, ‖g z - b‖ ≤ (2 * A) / r * ‖z‖⁻¹ := by
    filter_upwards [hinvnorm.eventually (gt_mem_nhds hr), hne] with z hz hz0
    have hzne : z ≠ 0 := hz0
    have hzU : z ∈ U := by
      simpa using hrU z⁻¹ (by simpa [mem_ball, dist_eq_norm] using hz) (inv_ne_zero hzne)
    exact le_of_tendsto (((hg.tendsto_at hzU).sub ha).norm)
      (Eventually.of_forall fun n => hest n hzne hz)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg (g z - b)) htail
  simpa [norm_inv] using hinvnorm.const_mul ((2 * A) / r)

#print axioms tendsto_infty_of_locallyUniform
#print axioms norm_sub_le_at_infty

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof




