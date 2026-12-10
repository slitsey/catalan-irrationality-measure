module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Limits
public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Bornology Set

theorem uniform_limit_of_escape {α E : Type*} [NormedAddCommGroup E]
    {H : ℂ → E} {M : E} {S : Set ℂ} {K : Set α} {F : ℕ → α → ℂ}
    (hH : Tendsto H (cobounded ℂ ⊓ 𝓟 S) (𝓝 M))
    (hF : ∀ R : ℝ, ∀ᶠ j : ℕ in atTop, ∀ z ∈ K, R ≤ ‖F j z‖ ∧ F j z ∈ S) :
    TendstoUniformlyOn (fun j z => H (F j z)) (fun _ => M) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he := hH.eventually (Metric.ball_mem_nhds M hε)
  obtain ⟨R, _, hR⟩ := ((Filter.hasBasis_cobounded_norm (E := ℂ)).inf_principal S).eventually_iff.mp he
  filter_upwards [hF R] with j hj z hz
  rw [dist_comm]
  exact hR (hj z hz)

theorem compact_uniform_escape {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K)
    (hf0 : ∀ z ∈ K, f z ≠ 0) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {S : Set ℂ} (hfS : ∀ z ∈ K, ∀ a : ℝ, 0 < a → (a : ℂ) * f z ∈ S) :
    ∀ R : ℝ, ∀ᶠ j : ℕ in atTop, ∀ z ∈ K,
      R ≤ ‖(s j : ℂ) * f z‖ ∧ (s j : ℂ) * f z ∈ S := by
  intro R
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hf.norm
    have hm : 0 < ‖f z₀‖ := norm_pos_iff.mpr (hf0 z₀ hz₀)
    have ht : Tendsto (fun j => s j * ‖f z₀‖) atTop atTop := hs.atTop_mul_const hm
    filter_upwards [hs.eventually_gt_atTop 0, ht.eventually_ge_atTop R] with j hj hR z hz
    constructor
    · calc R ≤ s j * ‖f z₀‖ := hR
        _ ≤ s j * ‖f z‖ := mul_le_mul_of_nonneg_left (hmin hz) hj.le
        _ = ‖(s j : ℂ) * f z‖ := by simp [norm_mul, Real.norm_of_nonneg hj.le]
    · exact hfS z hz (s j) hj
  · exact Eventually.of_forall fun _ z hz => False.elim (hne ⟨z, hz⟩)

theorem uniform_scaled_limit {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {H : ℂ → E} {M : E} {S : Set ℂ} {K : Set α} {f : α → ℂ}
    (hH : Tendsto H (cobounded ℂ ⊓ 𝓟 S) (𝓝 M))
    (hK : IsCompact K) (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hfS : ∀ z ∈ K, ∀ a : ℝ, 0 < a → (a : ℂ) * f z ∈ S) :
    TendstoUniformlyOn (fun j z => H ((s j : ℂ) * f z)) (fun _ => M) atTop K :=
  uniform_limit_of_escape hH (compact_uniform_escape hK hf hf0 hs hfS)

theorem uniform_scaled_limit_subset {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {H : ℂ → E} {M : E} {S : Set ℂ} {K L : Set α} {f : α → ℂ}
    (hH : Tendsto H (cobounded ℂ ⊓ 𝓟 S) (𝓝 M))
    (hL : IsCompact L) (hKL : K ⊆ L) (hf : ContinuousOn f L) (hf0 : ∀ z ∈ L, f z ≠ 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hfS : ∀ z ∈ K, ∀ a : ℝ, 0 < a → (a : ℂ) * f z ∈ S) :
    TendstoUniformlyOn (fun j z => H ((s j : ℂ) * f z)) (fun _ => M) atTop K := by
  have he := compact_uniform_escape hL hf hf0 hs (S := Set.univ) (fun _ _ _ _ => Set.mem_univ _)
  apply uniform_limit_of_escape hH
  intro R
  filter_upwards [he R, hs.eventually_gt_atTop 0] with j hj hsj z hz
  exact ⟨(hj z (hKL hz)).1, hfS z hz (s j) hsj⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
