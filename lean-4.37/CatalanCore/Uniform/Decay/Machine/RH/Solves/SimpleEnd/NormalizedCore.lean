module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.SectorPullback
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UniformGauges

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

def quarterGauge (z : ℂ) : Mat2 := Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)]

def rowDilation (j : ℕ) : Mat2 :=
  Matrix.diagonal ![(airyScale j : ℂ) ^ (1 / 4 : ℂ), (airyScale j : ℂ) ^ (-1 / 4 : ℂ)]

def scaledCore (k : Fin 4) (j : ℕ) (z : ℂ) : Mat2 :=
  rowDilation j * sectorAiry k ((airyScale j : ℂ) * z) *
    !![exp (AiryProof.phase ((airyScale j : ℂ) * z)), 0;
      0, exp (-(AiryProof.phase ((airyScale j : ℂ) * z)))]

theorem quarterGauge_cancel {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    quarterGauge z * !![((airyScale j : ℂ) * z) ^ (1 / 4 : ℂ), 0;
      0, ((airyScale j : ℂ) * z) ^ (-1 / 4 : ℂ)] = rowDilation j := by
  have h₁ : z ^ (-1 / 4 : ℂ) * z ^ (1 / 4 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hz]
    norm_num
  have h₂ : z ^ (1 / 4 : ℂ) * z ^ (-1 / 4 : ℂ) = 1 := by rw [mul_comm]; exact h₁
  simp only [one_div] at h₁ h₂
  rw [Complex.ofReal_mul_cpow (airyScale_nonneg j), Complex.ofReal_mul_cpow (airyScale_nonneg j)]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quarterGauge, rowDilation, Matrix.mul_apply, Fin.sum_univ_two]
  · calc z ^ (-1/4 : ℂ) * ((airyScale j : ℂ) ^ ((4:ℂ)⁻¹) * z ^ ((4:ℂ)⁻¹)) =
        (airyScale j : ℂ) ^ ((4:ℂ)⁻¹) * (z ^ (-1/4 : ℂ) * z ^ ((4:ℂ)⁻¹)) := by ring
      _ = _ := by rw [h₁]; ring
  · calc z ^ ((4:ℂ)⁻¹) * ((airyScale j : ℂ) ^ (-1/4 : ℂ) * z ^ (-1/4 : ℂ)) =
        (airyScale j : ℂ) ^ (-1/4 : ℂ) * (z ^ ((4:ℂ)⁻¹) * z ^ (-1/4 : ℂ)) := by ring
      _ = _ := by rw [h₂]; ring

theorem scaledCore_eq (k : Fin 4) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    scaledCore k j z = quarterGauge z *
      AiryProof.normalize (sectorAiry k) ((airyScale j : ℂ) * z) := by
  unfold scaledCore AiryProof.normalize
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, quarterGauge_cancel hz]

theorem compact_real_cpow_bound {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0) (p : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ K, ‖f z ^ (p : ℂ)‖ ≤ B := by
  have hc : ContinuousOn (fun z => ‖f z‖ ^ p) K :=
    hf.norm.rpow_const (fun z hz => Or.inl (norm_ne_zero_iff.mpr (hf0 z hz)))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz
  rw [Complex.norm_cpow_real]
  exact le_trans (by simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (f z)) p)] using hB z hz) (le_max_left _ _)

theorem compact_quarterGauge_bound {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ K, ‖quarterGauge (f z)‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := compact_real_cpow_bound hK hf hf0 (-1/4)
  obtain ⟨C, hC, hc⟩ := compact_real_cpow_bound hK hf hf0 (1/4)
  refine ⟨B+C, add_nonneg hB hC, ?_⟩
  intro z hz
  rw [quarterGauge, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hB hC)).mpr
  intro a
  fin_cases a
  · exact le_trans (by simpa using hb z hz) (le_add_of_nonneg_right hC)
  · exact le_trans (by simpa using hc z hz) (le_add_of_nonneg_left hB)

theorem scaledCore_uniform_limit {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0)
    (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (harg : ∀ z ∈ K, f z ∈ airySector θ k) :
    TendstoUniformlyOn (fun j z => scaledCore k j (f z))
      (fun z => quarterGauge (f z) * AiryProof.normalization) atTop K := by
  obtain ⟨B, hB, hb⟩ := compact_quarterGauge_bound hK hf hf0
  have ht := uniform_left_gauge (scaled_sector_limit hK hf hf0 k hθ harg) hB hb
  apply ht.congr
  exact Eventually.of_forall (fun j z hz => (scaledCore_eq k j (hf0 z hz)).symm)

theorem scaledCore_uniform_limit_subset {α : Type*} [TopologicalSpace α] {K L : Set α}
    (hL : IsCompact L) (hKL : K ⊆ L) {f : α → ℂ}
    (hf : ContinuousOn f L) (hf0 : ∀ z ∈ L, f z ≠ 0)
    (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (harg : ∀ z ∈ K, f z ∈ airySector θ k) :
    TendstoUniformlyOn (fun j z => scaledCore k j (f z))
      (fun z => quarterGauge (f z) * AiryProof.normalization) atTop K := by
  obtain ⟨B, hB, hb⟩ := compact_quarterGauge_bound hL hf hf0
  have ht := uniform_left_gauge (scaled_sector_limit_subset hL hKL hf hf0 k hθ harg) hB
    (fun z hz => hb z (hKL hz))
  apply ht.congr
  exact Eventually.of_forall (fun j z hz => (scaledCore_eq k j (hf0 z (hKL hz))).symm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
