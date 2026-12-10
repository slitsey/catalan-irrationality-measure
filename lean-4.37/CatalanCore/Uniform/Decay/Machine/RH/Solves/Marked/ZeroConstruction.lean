module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroAssembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroCorrection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.TupleDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroPrimitiveBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroExponential
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroLenses

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem zero_chart {P : Parameters} (hP : Admissible P) (C : Curve P) (δ : ℝ)
    (D : Lenses) (hD : D.Adapted C δ) :
    ∃ ρ > (0 : ℝ), Nonempty (Local P C δ D (ball (0 : ℂ) ρ)) := by
  obtain ⟨rG, hrG, G, hG, htrace⟩ := zero_phases_on_disc C
  have hG0 : ∀ a, AnalyticAt ℂ (G a) 0 := fun a => hG a 0 (by simpa using hrG)
  have htr : ∀ a, ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → C.g a z = G a z := by
    intro a
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrG] with z hz
    exact htrace a z hz
  obtain ⟨c, hc, hE⟩ := zero_correction_exponential_bound P G hG0
  obtain ⟨T, hT, hTsmall, hT1, hr⟩ := exists_zero_decay_radius P.b0 P.q0 hP.2.1 c 1 zero_lt_one
  let Tn : NNReal := ⟨T, hT.le⟩
  have hTn : (Tn : ℝ) = T := rfl
  have hTn1 : Tn ≤ 1 := by exact_mod_cast hT1
  obtain ⟨A, hA, hAest⟩ := zero_primitive_uniform_bound Tn (by exact hT) hTn1
  have hall := (zero_principal_germ C G hG0 htr).and ((lensMatrix_one_near_zero C D hD).and hE)
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  let S := min r0 (min rG (min 1 (min (-C.cb) (min C.s₁ (T / 4)))))
  have hS : 0 < S := by
    dsimp [S]
    exact lt_min hr0 (lt_min hrG (lt_min zero_lt_one (lt_min (by linarith) (lt_min h3 (by positivity)))))
  let ρ := S / 2
  have hρ : 0 < ρ := half_pos hS
  have hρS : ρ < S := by dsimp [ρ]; linarith
  have hb : ρ < r0 ∧ ρ < rG ∧ ρ < 1 ∧ ρ < -C.cb ∧ ρ < C.s₁ ∧ ρ < T / 4 := by
    simpa only [S, lt_min_iff] using hρS
  have hρR : ρ < T / 2 := by linarith [hb.2.2.2.2.2]
  obtain ⟨start, hstart⟩ := Filter.eventually_atTop.mp (StepsProof.eventually_offsets_adm hP)
  let f : ℕ → Offset P → ℝ → ℂ := fun j o =>
    zeroDensity (T / 2) (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat
  let F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat := fun j _ _ o z =>
    zeroGauge C G j z * zeroRaw (f j o) z
  let s : ℕ → Offset P → ℂ → ℂ := fun j o z => primitive (f j o) z *
    Complex.exp (((P.n0 * j : ℝ) : ℂ) * (G 2 z - G 3 z))
  refine ⟨ρ, hρ, zero_local_of_scalar C δ D hρ hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 F s start ?_ ?_ ?_⟩
  · intro j hj t k o
    exact zero_gauged_physical_frame C G hG hb.2.1.le (by positivity : 0 < T / 2)
      hb.2.2.1 hρR j o (hstart j hj o) t k
  · intro j hj t k o z hz him
    have hz0 := ball_subset_ball hb.1.le hz
    have hh := hball hz0
    change zeroGauge C G j z * zeroRaw (f j o) z * lensMatrix P D j t k o z * (outer C j z)⁻¹ = _
    rw [hh.2.1 j t k o, Matrix.mul_one]
    exact zero_normalized_correction C G j z (f j o) (hh.1 j)
  · intro ε hε
    have hεA : 0 < ε / A := div_pos hε hA
    filter_upwards [tuple_polynomial_uniform_small hP Tn (by exact hT) c (by exact hr) hεA,
      StepsProof.eventually_offsets_adm hP] with j hjL hjAdm
    intro o z hz him
    have hz0 := ball_subset_ball hb.1.le hz
    have hh := hball hz0
    have hzN : ‖z‖ ≤ T / 4 := by
      have hzρ : ‖z‖ < ρ := by simpa using hz
      linarith [hb.2.2.2.2.2]
    have hBj : 1 ≤ (Beta.tuple P j o).b.toNat := by
      have hbj : 1 ≤ (Beta.tuple P j o).b := (hjAdm o).2.2.2.1
      omega
    have hp := hAest (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat hBj z hzN him
    change ‖primitive (f j o) z * Complex.exp (((P.n0 * j : ℝ) : ℂ) * (G 2 z - G 3 z))‖ ≤ ε
    rw [norm_mul]
    have hpe : ‖primitive (f j o) z‖ ≤ A *
      (zeroPolynomialLipschitz (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat Tn : ℝ) := hp
    calc
      _ ≤ (A * (zeroPolynomialLipschitz (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat Tn : ℝ)) *
          Real.exp (c * j) := mul_le_mul hpe (hh.2.2 j) (norm_nonneg _) (by positivity)
      _ ≤ ε := by
        have hsmall := (lt_div_iff₀ hA).mp (hjL o)
        nlinarith

#print axioms zero_chart

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
