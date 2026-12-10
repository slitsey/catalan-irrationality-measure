module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelRows
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric Metric
open scoped Matrix.Norms.Operator
namespace Solves

theorem finite_marked {P : Parameters} (C : Curve P) : (marked C).Finite := by
  simp [marked]

/-- Uniform inverse bounds up to the real line make the analytic upper germ invertible there. -/
theorem Local.model_germ_unit {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U : Set ℂ}
    (A : Local P C δ D U) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (x : ℝ) (hxU : (x : ℂ) ∈ U)
    (hxmark : (x : ℂ) ∉ marked C) (G : ℂ → Mat)
    (hG : ∀ r a, AnalyticAt ℂ (fun z => G z r a) x)
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → A.M κ t o parity z = G z) : IsUnit (G x) := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let ζ : ℝ → ℂ := fun s => (x : ℂ) + (s : ℂ) * Complex.I
  have hζ : Continuous ζ := by fun_prop
  have hzlim : Tendsto ζ l (𝓝 (x : ℂ)) := by
    simpa [ζ] using (hζ.tendsto 0).mono_left nhdsWithin_le_nhds
  have hζim : ∀ s, (ζ s).im = s := by intro s; simp [ζ]
  have hopen : IsOpen (U \ marked C) := A.open_set.sdiff (finite_marked C).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hxU, hxmark⟩)
  have hK : closedBall (x : ℂ) (r / 2) ⊆ U \ marked C :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  obtain ⟨R, hR, hbound⟩ := A.model_bounded (closedBall (x : ℂ) (r / 2)) (isCompact_closedBall _ _) hK
  have hpos : ∀ᶠ s : ℝ in l, 0 < s := self_mem_nhdsWithin
  have hmem : ∀ᶠ s : ℝ in l, ζ s ∈ closedBall (x : ℂ) (r / 2) :=
    hzlim.eventually (closedBall_mem_nhds _ (by linarith : 0 < r / 2))
  have hunit : ∀ᶠ s : ℝ in l, IsUnit (A.M κ t o parity (ζ s)) := by
    filter_upwards [hpos, hmem] with s hs hsmem
    exact A.model_unit κ t hκ ht o parity (ζ s) (hK hsmem).1 (by rw [hζim]; exact hs.ne')
  have hinv : ∀ᶠ s : ℝ in l, ‖(A.M κ t o parity (ζ s))⁻¹‖ ≤ R := by
    filter_upwards [hpos, hmem] with s hs hsmem
    exact (hbound κ t hκ ht o parity (ζ s) hsmem (by rw [hζim]; exact hs.ne')).2
  have heq : (fun s : ℝ => G (ζ s)) =ᶠ[l] fun s => A.M κ t o parity (ζ s) := by
    filter_upwards [hzlim.eventually he, hpos] with s hs hp
    exact (hs (by rw [hζim]; exact hp)).symm
  have hlim : Tendsto (fun s : ℝ => A.M κ t o parity (ζ s)) l (𝓝 (G x)) :=
    Filter.Tendsto.congr' heq ((analyticAt_matrix_of_entries hG).continuousAt.tendsto.comp hzlim)
  exact isUnit_of_tendsto_bounded_inverse hlim hunit hinv

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

