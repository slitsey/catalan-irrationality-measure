module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneAssembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneFamily
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneNormalizedBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OnePhysicalBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OuterBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Lenses

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem one_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ) :
    ∃ ρ > (0 : ℝ), Nonempty (Local P C δ D (ball (1 : ℂ) ρ)) := by
  obtain ⟨c, hc, hE⟩ := outer_exponential_bound_near_real C 1
  have hall := (lensMatrix_one_near_one C D hD).and hE
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  let M := min r0 (min (1 / 4) (min (1 - C.s₂) (C.m₁ - 1)))
  have hM : 0 < M := by dsimp [M]; exact lt_min hr0 (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
  obtain ⟨ρ, hρ, hρM, hρ1, hr, hq⟩ := exists_one_decay_radius hP (2 * c) M (by positivity) hM
  have hb : ρ < r0 ∧ ρ < 1 / 4 ∧ ρ < 1 - C.s₂ ∧ ρ < C.m₁ - 1 := by
    simpa only [M, lt_min_iff] using hρM
  obtain ⟨K, hK, hlog⟩ := unit_disc_weighted_log_bound
  obtain ⟨H, hH, hHu, hHe, start, hF⟩ := one_exact_family hP C hρ hb.2.2.1 hb.2.2.2
  let F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat := fun j t k o z => H j z * onePhysicalRaw (Beta.tuple P j o) t k z
  refine ⟨ρ, hρ, one_local_of_errors C δ D hρ hb.2.1.le hb.2.2.1 hb.2.2.2 F start ?_ ?_⟩
  · intro j hj t k o
    exact hF j hj o t k
  · intro ε hε
    filter_upwards [one_uniform_error_decay hP hρ (by positivity : 0 ≤ 2 * c) hr hq K hε,
      eventually_one_offsets hP] with j hj hjAdm
    intro t ht k hk o z hz him
    have hzρ : ‖z - 1‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hz
    have hz0 := ball_subset_ball hb.1.le hz
    have hh := hball hz0
    have hk1 : ‖k‖ ≤ 1 := hk.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Nat.cast_nonneg j)))
    have hT := one_physical_triangle_bound hρ.le hb.2.1.le hK.le hlog
      (hjAdm o).2.1 (hjAdm o).2.2 ht hk1 hzρ.le
    have hZ : 0 ≤ oneLogError K (oneRowScale P ρ j o) (oneColumnScale P ρ j o) := by
      unfold oneLogError oneLogMajorant
      have hd := one_row_scale_nonneg P hρ.le j o
      have he := one_column_scale_nonneg P hρ.le j o
      positivity
    have hn := one_restored_uniform_bound (gapPhase_norm C j) (hzρ.le.trans hb.2.1.le) him
      (outer C j z) (onePhysicalTriangle (Beta.tuple P j o) t k z) (outer_unit C j z)
      (Real.exp_nonneg _) hZ (hh.2 j).1 (hh.2 j).2 hT.1 hT.2
    have heq : normalizedFrame P C D F j t k o z =
        oneRestored (oneModel (gapPhase C j) z) (outer C j z) (oneBase (Beta.sq z))
          (onePhysicalTriangle (Beta.tuple P j o) t k z) := by
      change (H j z * onePhysicalRaw (Beta.tuple P j o) t k z) * lensMatrix P D j t k o z * (outer C j z)⁻¹ = _
      rw [hHe j z hz him, hh.1 j t k o, Matrix.mul_one]
      simp only [oneRawGauge, onePrincipal, onePhysicalRaw, oneLogRaw, oneRestored,
        onePhysicalTriangle, Matrix.mul_assoc]
    have hexp : Real.exp (c * (j : ℝ)) ^ 2 = Real.exp ((2 * c) * (j : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hbound : 64 * Real.exp (c * (j : ℝ)) ^ 2 *
        oneLogError K (oneRowScale P ρ j o) (oneColumnScale P ρ j o) ≤ ε := by
      rw [hexp]
      nlinarith [hj o]
    rw [heq]
    exact ⟨hn.1.trans hbound, hn.2.trans hbound⟩

#print axioms one_chart

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
