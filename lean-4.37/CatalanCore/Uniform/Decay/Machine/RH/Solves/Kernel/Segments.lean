module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Paths

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Set Filter Topology CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
open scoped NNReal

private theorem segment_lipschitz (x p : ℂ) :
    LipschitzWith ‖p - x‖₊ (fun t : ℝ => x + t • (p - x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, show x + s • (p - x) - (x + t • (p - x)) = (s - t) • (p - x) by module]
  simp [norm_smul, Real.dist_eq, mul_comm, ← Complex.ofReal_sub]

/-- Attach real endpoints to a Lipschitz path in the open upper half-plane. -/
theorem upper_path_from_middle {U : Set ℂ} (x y p q : ℂ)
    (hxim : x.im = 0) (hyim : y.im = 0) (σ : ℝ → ℂ) (K : ℝ≥0)
    (hσlip : LipschitzWith K σ) (hσ0 : σ 0 = p) (hσ1 : σ 1 = q)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U ∧ 0 < (σ t).im)
    (hfirst : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (p - x) ∈ U)
    (hlast : ∀ t ∈ Icc (0 : ℝ) 1, q + t • (y - q) ∈ U) :
    ∃ Λ : ℝ≥0, ∃ γ : ℝ → ℂ, LipschitzWith Λ γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im) := by
  let f : ℝ → ℂ := fun t => x + (3 * t) • (p - x)
  let m : ℝ → ℂ := fun t => σ (3 * t - 1)
  let g : ℝ → ℂ := fun t => q + (3 * t - 2) • (y - q)
  obtain ⟨Kf, hf⟩ : ∃ Kf : ℝ≥0, LipschitzWith Kf f := by
    refine ⟨‖p - x‖₊ * ‖(3 : ℝ)‖₊, ?_⟩
    simpa only [f, Function.comp_def, add_zero] using
      (segment_lipschitz x p).comp (lipschitz_affine 3 0)
  obtain ⟨Km, hm⟩ : ∃ Km : ℝ≥0, LipschitzWith Km m := by
    refine ⟨K * ‖(3 : ℝ)‖₊, ?_⟩
    simpa only [m, Function.comp_def, sub_eq_add_neg] using
      hσlip.comp (lipschitz_affine 3 (-1))
  obtain ⟨Kg, hg⟩ : ∃ Kg : ℝ≥0, LipschitzWith Kg g := by
    refine ⟨‖y - q‖₊ * ‖(3 : ℝ)‖₊, ?_⟩
    simpa only [g, Function.comp_def, sub_eq_add_neg] using
      (segment_lipschitz q y).comp (lipschitz_affine 3 (-2))
  have he23 : m (2 / 3 : ℝ) = g (2 / 3) := by norm_num [m, g, hσ1]
  let v : ℝ → ℂ := fun t => if t ≤ (2 / 3 : ℝ) then m t else g t
  have hv : LipschitzWith (Km + Kg) v := lipschitz_paste hm hg (2 / 3) he23
  have he13 : f (1 / 3 : ℝ) = v (1 / 3) := by norm_num [f, v, m, hσ0]
  let γ : ℝ → ℂ := fun t => if t ≤ (1 / 3 : ℝ) then f t else v t
  have hγ : LipschitzWith (Kf + (Km + Kg)) γ := lipschitz_paste hf hv (1 / 3) he13
  refine ⟨_, γ, hγ, ?_, ?_, ?_, ?_⟩
  · norm_num [γ, f]
  · norm_num [γ, v, g]
  · intro t ht
    dsimp [γ, v]
    split_ifs with h13 h23
    · exact hfirst _ ⟨by linarith [ht.1], by linarith⟩
    · exact (hσ _ ⟨by linarith, by linarith⟩).1
    · exact hlast _ ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    have hpim : 0 < p.im := by simpa only [hσ0] using (hσ 0 (by constructor <;> norm_num)).2
    have hqim : 0 < q.im := by simpa only [hσ1] using (hσ 1 (by constructor <;> norm_num)).2
    dsimp [γ, v]
    split_ifs with h13 h23
    · have hh : 0 < (3 * t) * p.im := mul_pos (by linarith [ht.1]) hpim
      simpa [f, hxim, Complex.smul_im] using hh
    · exact (hσ _ ⟨by linarith, by linarith⟩).2
    · have he : (g t).im = (3 - 3 * t) * q.im := by
        simp only [g, Complex.add_im, Complex.smul_im, Complex.sub_im, hyim]
        ring
      rw [he]
      exact mul_pos (by linarith [ht.2]) hqim

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof



