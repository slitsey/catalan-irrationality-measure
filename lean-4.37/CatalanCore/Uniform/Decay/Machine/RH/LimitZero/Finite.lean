module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Maximum

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open InnerProductSpace MeasureTheory Metric Set Filter Topology

/-- Finite sums of harmonic functions are harmonic. -/
theorem harmonicOnNhd_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ → ℝ)
    {U : Set ℂ} (hf : ∀ p ∈ s, HarmonicOnNhd (f p) U) :
    HarmonicOnNhd (fun z => ∑ p ∈ s, f p z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (harmonicOnNhd_const (0 : ℝ) : HarmonicOnNhd (fun _ : ℂ => (0 : ℝ)) U)
  | @insert p s hp ih =>
    have h := (hf p (Finset.mem_insert_self _ _)).add
      (ih (fun q hq => hf q (Finset.mem_insert_of_mem hq)))
    simpa only [Finset.sum_insert hp, Pi.add_def] using h

/-- The maximum principle ignores finitely many bounded exceptional points.
The radius bounds only the logarithmic perturbation used in the proof. -/
theorem SubharmonicOn.le_of_le_frontier_finite_of_radius
    {u : ℂ → ℝ} {U : Set ℂ} (K : Finset ℂ) {m M R : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : SubharmonicOn u (U \ (K : Set ℂ)))
    (huc : ContinuousOn u (closure U \ (K : Set ℂ)))
    (hM : ∀ z ∈ closure U \ (K : Set ℂ), u z ≤ M)
    (hR : ∀ z ∈ closure U, ∀ p ∈ K, ‖z - p‖ ≤ R)
    (hb : ∀ z ∈ frontier U \ (K : Set ℂ), u z ≤ m) :
    ∀ z ∈ closure U \ (K : Set ℂ), u z ≤ m := by
  classical
  let Q : ℂ → ℝ := fun z => ∑ p ∈ K, (Real.log R - Real.log ‖z - p‖)
  have hUS : IsOpen (U \ (K : Set ℂ)) := hU.sdiff K.finite_toSet.isClosed
  have hQ : HarmonicOnNhd Q (K : Set ℂ)ᶜ := by
    apply harmonicOnNhd_finset_sum K
    intro p hp z hz
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr (by intro heq; exact hz (heq ▸ hp))
    exact (harmonicAt_const (Real.log R)).sub ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hzp)
  have hterm (z : ℂ) (hz : z ∈ closure U \ (K : Set ℂ)) (p : ℂ) (hp : p ∈ K) :
      0 ≤ Real.log R - Real.log ‖z - p‖ := by
    have hzp : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by intro heq; exact hz.2 (heq ▸ hp)))
    exact sub_nonneg.mpr (Real.log_le_log hzp (hR z hz.1 p hp))
  have hQ0 (z : ℂ) (hz : z ∈ closure U \ (K : Set ℂ)) : 0 ≤ Q z :=
    Finset.sum_nonneg (fun p hp => hterm z hz p hp)
  have hQp (z : ℂ) (hz : z ∈ closure U \ (K : Set ℂ)) (p : ℂ) (hp : p ∈ K) :
      Real.log R - Real.log ‖z - p‖ ≤ Q z :=
    Finset.single_le_sum (fun q hq => hterm z hz q hq) hp
  have hε (ε : ℝ) (hε : 0 < ε) : ∀ z ∈ closure U \ (K : Set ℂ), u z - ε * Q z ≤ m := by
    have hg : SubharmonicOn (fun z => u z - ε * Q z) (U \ (K : Set ℂ)) := by
      simpa only [Pi.sub_def, Pi.smul_def, smul_eq_mul] using
        hu.sub_harmonicOnNhd ((hQ.mono (fun (z : ℂ) (hz : z ∈ U \ (K : Set ℂ)) => hz.2)).const_smul (c := ε)) hUS
    have hQc : ContinuousOn Q (closure U \ (K : Set ℂ)) :=
      hQ.continuousOn.mono (fun _ hz => hz.2)
    apply hg.le_of_le_frontier_of_eventually_le hU hUb K.finite_toSet.isClosed
      (huc.sub (hQc.const_smul ε))
    · intro p hp
      let T := Real.log R - (M - m) / ε
      have hsmall : ∀ᶠ z : ℂ in 𝓝 p, ‖z - p‖ < Real.exp T := by
        have hc : ContinuousAt (fun z : ℂ => ‖z - p‖) p := by fun_prop
        have hh : ∀ᶠ t : ℝ in 𝓝 (‖p - p‖), t < Real.exp T := by
          simpa only [sub_self, norm_zero] using (eventually_lt_nhds (Real.exp_pos T))
        exact hc.eventually hh
      filter_upwards [hsmall] with z hz hzU
      have hzp : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by intro heq; exact hzU.2 (heq ▸ hp)))
      have hlog : Real.log ‖z - p‖ < T := (Real.log_lt_iff_lt_exp hzp).mpr hz
      have hlarge := hQp z hzU p hp
      have hM' := hM z hzU
      have hdiv : ε * ((M - m) / ε) = M - m := mul_div_cancel₀ _ hε.ne'
      have hmul := mul_le_mul_of_nonneg_left hlarge hε.le
      dsimp [T] at hlog
      nlinarith
    · intro z hz
      have h0 := mul_nonneg hε.le (hQ0 z ⟨frontier_subset_closure hz.1, hz.2⟩)
      linarith [hb z hz]
  intro z hz
  have ht : Tendsto (fun ε : ℝ => u z - ε * Q z) (𝓝[>] 0) (𝓝 (u z)) := by
    have hc : Continuous (fun ε : ℝ => u z - ε * Q z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall (fun ε hεpos => hε ε hεpos z hz))

/-- A bounded subharmonic function obeys the maximum principle with finitely many
exceptional points, with no boundary condition at those points. -/
theorem SubharmonicOn.le_of_le_frontier_finite
    {u : ℂ → ℝ} {U : Set ℂ} (K : Finset ℂ) {m M : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : SubharmonicOn u (U \ (K : Set ℂ)))
    (huc : ContinuousOn u (closure U \ (K : Set ℂ)))
    (hM : ∀ z ∈ closure U \ (K : Set ℂ), u z ≤ M)
    (hb : ∀ z ∈ frontier U \ (K : Set ℂ), u z ≤ m) :
    ∀ z ∈ closure U \ (K : Set ℂ), u z ≤ m := by
  classical
  obtain ⟨C, hC⟩ := hUb.closure.exists_norm_le
  apply hu.le_of_le_frontier_finite_of_radius K hU hUb huc hM
    (R := C + ∑ p ∈ K, ‖p‖) _ hb
  intro z hz p hp
  calc
    ‖z - p‖ ≤ ‖z‖ + ‖p‖ := norm_sub_le _ _
    _ ≤ C + ∑ q ∈ K, ‖q‖ := add_le_add (hC z hz)
      (Finset.single_le_sum (fun q _ => norm_nonneg q) hp)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero




