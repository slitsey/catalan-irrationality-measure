module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroPhysical
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.GaugeExact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-- The four upper phases extend on one fixed disc, independent of size and word offset. -/
theorem zero_phases_on_disc {P : Parameters} (C : Curve P) :
    ∃ r > (0 : ℝ), ∃ G : Fin 4 → ℂ → ℂ,
      (∀ a, AnalyticOnNhd ℂ (G a) (ball (0 : ℂ) r)) ∧
      ∀ a z, z ∈ ball (0 : ℂ) r → 0 ≤ z.im → C.g a z = G a z := by
  choose G hG heq using (fun a : Fin 4 => zero_phase_extension C a)
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a : Fin 4,
      AnalyticAt ℂ (G a) z ∧ (0 ≤ z.im → C.g a z = G a z) := by
    rw [Filter.eventually_all]
    intro a
    exact (hG a).eventually_analyticAt.and (heq a)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r, hr, G, ?_, ?_⟩
  · intro a z hz
    exact (hball hz a).1
  · intro a z hz him
    exact (hball hz a).2 him

noncomputable def zeroGauge {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (j : ℕ) (z : ℂ) : Mat :=
  Matrix.diagonal fun a => Complex.exp ((P.n0 * j : ℝ) * G a z) *
    (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a

theorem zeroGauge_analytic {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (j : ℕ) {z : ℂ} (hG : ∀ a, AnalyticAt ℂ (G a) z) : AnalyticAt ℂ (zeroGauge C G j) z := by
  unfold zeroGauge
  apply analyticAt_matrix_of_entries
  intro r a
  by_cases hra : r = a
  · subst a
    simp only [Matrix.diagonal_apply_eq]
    exact ((analyticAt_const.mul (hG r)).cexp).mul analyticAt_const
  · simp only [Matrix.diagonal_apply_ne _ hra]
    exact analyticAt_const

theorem zeroGauge_unit {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    IsUnit (zeroGauge C G j z) := by
  unfold zeroGauge
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [freePhase, Complex.exp_ne_zero]

theorem zeroGauge_eq_outer_upper {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    (j : ℕ) {z : ℂ} (him : 0 ≤ z.im) (hG : ∀ a, C.g a z = G a z) :
    zeroGauge C G j z = outer C j z := by
  unfold zeroGauge outer
  congr 1
  funext a
  rw [← hG a]
  simp only [phase, if_pos him]

/-- Restoring the actual exponential diagonal preserves both exact row directions. -/
theorem zero_gauged_physical_frame {P : Parameters} (C : Curve P) (G : Fin 4 → ℂ → ℂ)
    {r R ρ : ℝ} (hG : ∀ a, AnalyticOnNhd ℂ (G a) (ball (0 : ℂ) r))
    (hρr : ρ ≤ r) (hR : 0 < R) (hρ1 : ρ < 1) (hρR : ρ < R)
    (j : ℕ) (o : Offset P) (hp : (Beta.tuple P j o).Adm) (t k : ℂ) :
    ZeroFrame (ball (0 : ℂ) ρ) (Beta.tuple P j o) t k
      (fun z => zeroGauge C G j z *
        zeroRaw (zeroDensity R (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat) z) := by
  apply (zero_physical_frame hp t k hR hρ1 hρR).left_gauge
  · intro z hz
    exact zeroGauge_analytic C G j (fun a => hG a z (ball_subset_ball hρr hz))
  · intro z _
    exact zeroGauge_unit C G j z

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
