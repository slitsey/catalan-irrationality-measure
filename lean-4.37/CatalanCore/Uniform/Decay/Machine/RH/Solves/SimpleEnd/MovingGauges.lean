module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UniformGauges

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Set

theorem uniform_moving_right_gauge {ι α β R : Type*} [NormedRing R] {l : Filter ι}
    {K : Set α} {F : ι → α → R} {f : α → R} {D : ι → β → α → R} {B : ℝ}
    (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B)
    (hD : ∀ j p z, z ∈ K → ‖D j p z‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ p z, z ∈ K → ‖F j z*D j p z-f z*D j p z‖ ≤ ε := by
  have hden : 0 < B+1 := by linarith
  have hδ : 0 < ε/(B+1) := div_pos hε hden
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF (ε/(B+1)) hδ] with j hj p z hz
  have hd : ‖F j z-f z‖ < ε/(B+1) := by
    simpa only [dist_eq_norm,norm_sub_rev] using hj z hz
  calc
    ‖F j z*D j p z-f z*D j p z‖ = ‖(F j z-f z)*D j p z‖ := by rw [sub_mul]
    _ ≤ ‖F j z-f z‖*‖D j p z‖ := norm_mul_le _ _
    _ ≤ (ε/(B+1))*B := mul_le_mul hd.le (hD j p z hz) (norm_nonneg _) (le_of_lt hδ)
    _ ≤ (ε/(B+1))*(B+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := by field_simp

theorem uniform_moving_left_gauge {ι α β R : Type*} [NormedRing R] {l : Filter ι}
    {K : Set α} {F : ι → α → R} {f : α → R} {D : ι → β → α → R} {B : ℝ}
    (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B)
    (hD : ∀ j p z, z ∈ K → ‖D j p z‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ p z, z ∈ K → ‖D j p z*F j z-D j p z*f z‖ ≤ ε := by
  have hden : 0 < B+1 := by linarith
  have hδ : 0 < ε/(B+1) := div_pos hε hden
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF (ε/(B+1)) hδ] with j hj p z hz
  have hd : ‖F j z-f z‖ < ε/(B+1) := by
    simpa only [dist_eq_norm,norm_sub_rev] using hj z hz
  calc
    ‖D j p z*F j z-D j p z*f z‖ = ‖D j p z*(F j z-f z)‖ := by rw [mul_sub]
    _ ≤ ‖D j p z‖*‖F j z-f z‖ := norm_mul_le _ _
    _ ≤ B*(ε/(B+1)) := mul_le_mul (hD j p z hz) hd.le (norm_nonneg _) hB
    _ ≤ (B+1)*(ε/(B+1)) := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = ε := by field_simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
