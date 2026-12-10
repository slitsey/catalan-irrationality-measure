module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LocalBounds

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- Uniform bounds for the normalized physical solution on a compact set away from marked points. -/
theorem normalized_solution_bounds {P : Parameters} {C : Curve P} {δ θ L : ℝ} {D : Lenses}
    (X : Charts P C δ D) (hX : ChartBounds X θ L) (K : Set ℂ) (hK : IsCompact K)
    (hKm : K ⊆ (marked C)ᶜ) :
    ∃ B > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) → ∀ o : Offset P, ∀ Y : ℂ → Mat,
      Beta.IsSol (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k Y →
      ∀ z ∈ K, z.im ≠ 0 →
        ‖outerConstant C j * Y z * lensMatrix P D j (Complex.exp (φ * Complex.I)) k o z * (outer C j z)⁻¹‖ ≤ B ∧
        ‖(outerConstant C j * Y z * lensMatrix P D j (Complex.exp (φ * Complex.I)) k o z * (outer C j z)⁻¹)⁻¹‖ ≤ B := by
  have hKi (i : Fin X.count) : IsCompact (K ∩ X.V i) := hK.inter_right (X.closed_V i)
  have hKUi (i : Fin X.count) : K ∩ X.V i ⊆ X.large i \ marked C := by
    intro z hz
    exact ⟨X.subordinate i (subset_closure (X.V_subset i hz.2)), hKm hz.1⟩
  choose Bi hBi hloc using (fun i : Fin X.count => local_normalized_bounds X i (K ∩ X.V i) (hKi i) (hKUi i))
  obtain ⟨A, hA⟩ := hX
  let M := (∑ i : Fin X.count, Bi i) + 1
  have hsum : 0 ≤ ∑ i : Fin X.count, Bi i := Finset.sum_nonneg (fun i _ => (hBi i).le)
  have hM : 0 < M := by dsimp [M]; linarith
  have hBiM (i : Fin X.count) : Bi i ≤ M := by
    have hh : Bi i ≤ ∑ q : Fin X.count, Bi q :=
      Finset.single_le_sum (fun q _ => (hBi q).le) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hlocall := Filter.eventually_all.mpr hloc
  have hstart : ∀ᶠ j : ℕ in atTop, ∀ i : Fin X.count, (X.chart i).start ≤ j :=
    Filter.eventually_all.mpr (fun i => eventually_ge_atTop _)
  refine ⟨(|A| + 1) * M, by positivity, ?_⟩
  filter_upwards [hA, hlocall, hstart] with j hjA hjloc hjstart
  intro φ hφ k hk o Y hY z hz hz0
  obtain ⟨i, hi⟩ := X.V_cover z
  have hzV : z ∈ X.V i := interior_subset hi
  have hzKi : z ∈ K ∩ X.V i := ⟨hz, hzV⟩
  let t := Complex.exp (φ * Complex.I)
  have ht : ‖t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hFu := (X.chart i).unit j (hjstart i) t ht k hk o z ((hKUi i hzKi).1) hz0
  have hFi : ((X.chart i).F j t k o z)⁻¹ * (X.chart i).F j t k o z = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hFu)
  let H := outerConstant C j * Y z * ((X.chart i).F j t k o z)⁻¹
  let N := (X.chart i).F j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹
  let Z := outerConstant C j * Y z * lensMatrix P D j t k o z * (outer C j z)⁻¹
  have hprod : H * N = Z := by
    dsimp [H, N, Z]
    calc
      _ = outerConstant C j * Y z *
          (((X.chart i).F j t k o z)⁻¹ * (X.chart i).F j t k o z) *
          lensMatrix P D j t k o z * (outer C j z)⁻¹ := by noncomm_ring
      _ = _ := by rw [hFi]; simp
  have hH := ((hjA φ hφ k hk o).2 Y hY i z hzV hz0).2
  have hN := hjloc i t ht k hk o z hzKi hz0
  have hHH : ‖H‖ ≤ |A| + 1 := hH.1.trans ((le_abs_self A).trans (by linarith))
  have hHHi : ‖H⁻¹‖ ≤ |A| + 1 := hH.2.trans ((le_abs_self A).trans (by linarith))
  have hNN : ‖N‖ ≤ M := hN.1.trans (hBiM i)
  have hNNi : ‖N⁻¹‖ ≤ M := hN.2.trans (hBiM i)
  change ‖Z‖ ≤ (|A| + 1) * M ∧ ‖Z⁻¹‖ ≤ (|A| + 1) * M
  rw [← hprod]
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hHH hNN (norm_nonneg _) (by positivity))
  · rw [Matrix.mul_inv_rev]
    calc
      ‖N⁻¹ * H⁻¹‖ ≤ ‖N⁻¹‖ * ‖H⁻¹‖ := norm_mul_le _ _
      _ ≤ M * (|A| + 1) := mul_le_mul hNNi hHHi (norm_nonneg _) hM.le
      _ = _ := mul_comm _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
