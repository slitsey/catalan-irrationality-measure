module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Projection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LoopApproximation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Contraction

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology CatalanMeasure.Parametric
open scoped NNReal

theorem reaches_lipschitz_loop {P : Parameters} (C : Curve P) {ρ : ℝ} (hρ : C.Reaches ρ) :
    ∃ r : ℝ, r < ρ ∧ ∃ Λ : ℝ≥0, ∃ γ : ℝ → ℂ, LipschitzWith Λ γ ∧
      ((γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1) ∧
      ((γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im) ∧
      IsCompact (Beta.loop γ) ∧
      ∀ z ∈ Beta.loop γ, z ∉ marked C ∧ C.height (upperProjection z) < r := by
  obtain ⟨v, hv, hv0, hv1, hvpos, hvheight⟩ := hρ
  have hvup : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (v t).im := by
    intro t ht
    by_cases h0 : t = 0
    · simpa [h0, hv0.1]
    by_cases h1 : t = 1
    · simpa [h1, hv1.1]
    exact (hvpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩).le
  have hvne : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 ∧ v t ≠ 1 ∧ v t ≠ -1 := by
    intro t ht
    by_cases h0 : t = 0
    · subst t
      constructor
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hv0.2.1]
      constructor
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hv0.2.2]
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hv0.2.1]
    by_cases h1 : t = 1
    · subst t
      constructor
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hv1.2.2]
      constructor
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hv1.2.2]
      · intro h; have := congrArg Complex.re h; simp at this; linarith [hv1.2.1]
    have hp := hvpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    constructor
    · intro h; simpa [h] using hp
    constructor <;> intro h <;> simpa [h] using hp
  have hcont : ContinuousOn (fun t => C.height (upperProjection (v t))) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((reflected_height_continuousAt C (v t) (hvne t ht).1
      (hvne t ht).2.1 (hvne t ht).2.2).comp hv.continuousAt).continuousWithinAt
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont
  have htρ : C.height (upperProjection (v t)) < ρ := by
    rw [upperProjection_eq_self (hvup t ht)]
    exact hvheight t ht
  let r := (C.height (upperProjection (v t)) + ρ) / 2
  have hmaxr : C.height (upperProjection (v t)) < r := by dsimp [r]; linarith
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hvU : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ heightDomain C r := by
    intro s hs
    exact ⟨(hvne s hs).1, (hvne s hs).2.1, (hvne s hs).2.2, lt_of_le_of_lt (hmax hs) hmaxr⟩
  have hfinite : (marked C).Finite := by simp [marked]
  have hreal : ∀ z ∈ marked C, z.im = 0 := by
    intro z hz
    simp only [marked, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with h | h | h | h | h | h | h | h | h <;> subst z <;> simp
  obtain ⟨Λ, γ, hγ, hγ0, hγ1, hγpos, hγU⟩ := lipschitz_upper_path
    (isOpen_heightDomain C r) hfinite hreal v hv hv0 hv1 hvpos hvU
  refine ⟨r, hrρ, Λ, γ, hγ, hγ0, hγ1, hγpos, Beta.isCompact_loop hγ.continuous, ?_⟩
  intro z hz
  rcases hz with ⟨s, hs, rfl⟩ | ⟨w, ⟨s, hs, rfl⟩, rfl⟩
  · exact ⟨(hγU s hs).2, (hγU s hs).1.2.2.2⟩
  · have heq : upperProjection (starRingEnd ℂ (γ s)) = upperProjection (γ s) := by
      apply Complex.ext <;> simp [upperProjection]
    refine ⟨?_, ?_⟩
    · intro hm
      have him := hreal _ hm
      have he : starRingEnd ℂ (γ s) = γ s := by
        have hzero : (γ s).im = 0 := by simpa using him
        apply Complex.ext <;> simp [hzero]
      exact (hγU s hs).2 (he ▸ hm)
    · rw [heq]
      exact (hγU s hs).1.2.2.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

