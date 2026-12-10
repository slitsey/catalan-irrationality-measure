module

public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Set

theorem uniform_left_gauge {ι α R : Type*} [NormedRing R] {K : Set α} {l : Filter ι}
    {F : ι → α → R} {f E : α → R} {B : ℝ}
    (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B)
    (hE : ∀ z ∈ K, ‖E z‖ ≤ B) :
    TendstoUniformlyOn (fun j z => E z * F j z) (fun z => E z * f z) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < B + 1 := by linarith
  have hδ : 0 < ε / (B+1) := div_pos hε hden
  have he := Metric.tendstoUniformlyOn_iff.mp hF (ε / (B+1)) hδ
  filter_upwards [he] with j hj z hz
  have hd : ‖f z - F j z‖ < ε / (B+1) := by simpa [dist_eq_norm, norm_sub_rev] using hj z hz
  calc
    dist (E z * f z) (E z * F j z) = ‖E z * (f z - F j z)‖ := by rw [dist_eq_norm, mul_sub]
    _ ≤ ‖E z‖ * ‖f z - F j z‖ := norm_mul_le _ _
    _ ≤ B * ‖f z - F j z‖ := mul_le_mul_of_nonneg_right (hE z hz) (norm_nonneg _)
    _ ≤ B * (ε / (B+1)) := mul_le_mul_of_nonneg_left hd.le hB
    _ < (B+1) * (ε / (B+1)) := mul_lt_mul_of_pos_right (by linarith) hδ
    _ = ε := by field_simp

theorem uniform_right_gauge {ι α R : Type*} [NormedRing R] {K : Set α} {l : Filter ι}
    {F : ι → α → R} {f D : α → R} {B : ℝ}
    (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B)
    (hD : ∀ z ∈ K, ‖D z‖ ≤ B) :
    TendstoUniformlyOn (fun j z => F j z * D z) (fun z => f z * D z) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < B + 1 := by linarith
  have hδ : 0 < ε / (B+1) := div_pos hε hden
  have he := Metric.tendstoUniformlyOn_iff.mp hF (ε / (B+1)) hδ
  filter_upwards [he] with j hj z hz
  have hd : ‖f z - F j z‖ < ε / (B+1) := by simpa [dist_eq_norm, norm_sub_rev] using hj z hz
  calc
    dist (f z * D z) (F j z * D z) = ‖(f z - F j z) * D z‖ := by rw [dist_eq_norm, sub_mul]
    _ ≤ ‖f z - F j z‖ * ‖D z‖ := norm_mul_le _ _
    _ ≤ ‖f z - F j z‖ * B := mul_le_mul_of_nonneg_left (hD z hz) (norm_nonneg _)
    _ ≤ (ε / (B+1)) * B := mul_le_mul_of_nonneg_right hd.le hB
    _ < (ε / (B+1)) * (B+1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := by field_simp

theorem uniform_two_gauges {ι α R : Type*} [NormedRing R] {K : Set α} {l : Filter ι}
    {F : ι → α → R} {f E D : α → R} {B C : ℝ}
    (hF : TendstoUniformlyOn F f l K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hE : ∀ z ∈ K, ‖E z‖ ≤ B) (hD : ∀ z ∈ K, ‖D z‖ ≤ C) :
    TendstoUniformlyOn (fun j z => E z * F j z * D z)
      (fun z => E z * f z * D z) l K :=
  uniform_right_gauge (uniform_left_gauge hF hB hE) hC hD

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

