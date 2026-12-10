module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.DensityBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.DecayRadius

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

noncomputable def densityMajorant (P : Parameters) (M K S : ℝ) (j : ℕ) (o : Offset P) (a : Fin 2) : ℝ :=
  M ^ j * K ^ (Beta.tuple P j o).g.toNat * K * S ^ (densityOrder (Beta.tuple P j o) a).toNat *
    (1 + S) ^ (Beta.tuple P j o).h.toNat

theorem densityMajorant_nonneg (P : Parameters) {M K S : ℝ} (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hS : 0 ≤ S) (j : ℕ) (o : Offset P) (a : Fin 2) :
    0 ≤ densityMajorant P M K S j o a := by unfold densityMajorant; positivity

theorem inverseDensity_bound {P : Parameters} (C : Curve P) (j : ℕ) (o : Offset P) (a : Fin 2)
    (hm : 0 ≤ densityOrder (Beta.tuple P j o) a) (hh : 0 ≤ (Beta.tuple P j o).h)
    (hg : 0 ≤ (Beta.tuple P j o).g) {w : ℂ} {M K S : ℝ} (hM : 0 ≤ M)
    (hE : ‖inverseGauge C j (a.castLE (by decide)) w‖ ≤ M ^ j)
    (hw : ‖w‖ ≤ S) (hU : ‖1 + inverseRoot w‖ ≤ K)
    (hUi : ‖(1 + inverseRoot w)⁻¹‖ ≤ K) (hqi : ‖(inverseRoot w)⁻¹‖ ≤ K) :
    ‖inverseDensity C j (Beta.tuple P j o) (a.castLE (by decide))
      (rowExponent (Beta.tuple P j o) a) (rowDegree (Beta.tuple P j o) a) w‖ ≤
        densityMajorant P M K S j o a := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hqi
  have hS : 0 ≤ S := (norm_nonneg w).trans hw
  rw [inverseDensity, norm_mul]
  calc
    _ ≤ M ^ j * (S ^ (densityOrder (Beta.tuple P j o) a).toNat *
        (1 + S) ^ (Beta.tuple P j o).h.toNat * K ^ (Beta.tuple P j o).g.toNat * K) :=
      mul_le_mul hE (inverseCore_bound _ a hm hh hg hw hU hUi hqi) (norm_nonneg _) (by positivity)
    _ = densityMajorant P M K S j o a := by unfold densityMajorant; ring

theorem densityMajorant_decay {P : Parameters} (hP : Admissible P) (o : Offset P) (a : Fin 2)
    {M K S : ℝ} (hM : 0 < M) (hK : 0 < K) (hS : 0 < S)
    (hr : (densitySlope P a : ℝ) * Real.log S + (P.h0 : ℝ) * Real.log (1 + S) +
      (2 * Real.log M + (P.g0 : ℝ) * Real.log K) < 0) :
    Tendsto (fun j : ℕ => densityMajorant P M K S j o a * M ^ j) atTop (𝓝 0) := by
  let A := K * Real.exp (((offset P o).g : ℝ) * Real.log K)
  have ht := (density_power_decay hP o a S (2 * Real.log M + (P.g0 : ℝ) * Real.log K) hS hr).const_mul A
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [StepsProof.eventually_tuple_adm hP o] with j hj
  have hgR : ((Beta.tuple P j o).g.toNat : ℝ) = ((Beta.tuple P j o).g : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hj.2.1
  have hpM : M ^ j = Real.exp (Real.log M * j) := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hM]
  have hpK : K ^ (Beta.tuple P j o).g.toNat =
      Real.exp (((P.g0 : ℝ) * j + (offset P o).g) * Real.log K) := by
    rw [← tuple_g_real, ← hgR, Real.exp_natCast_mul, Real.exp_log hK]
  dsimp only [densityMajorant, A]
  rw [hpM, hpK]
  have he : Real.exp (Real.log M * j) *
      Real.exp (((P.g0 : ℝ) * j + (offset P o).g) * Real.log K) * Real.exp (Real.log M * j) =
      Real.exp (((offset P o).g : ℝ) * Real.log K) *
        Real.exp ((2 * Real.log M + (P.g0 : ℝ) * Real.log K) * j) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  linear_combination -he * K * S ^ (densityOrder (Beta.tuple P j o) a).toNat *
    (1 + S) ^ (Beta.tuple P j o).h.toNat

#print axioms densityMajorant_decay

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
