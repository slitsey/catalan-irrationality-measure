module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.ArcMeasure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner

theorem cauchy_kernel_integrable {μ : Measure ℂ} [IsFiniteMeasure μ] {K : Set ℂ}
    (hK : IsClosed K) (hμ : ∀ᵐ s ∂μ, s ∈ K) {z : ℂ} (hz : z ∉ K) :
    Integrable (fun s : ℂ => (z-s)⁻¹) μ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  apply Integrable.of_bound ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) δ⁻¹
  filter_upwards [hμ] with s hs
  change ‖(z-s)⁻¹‖ ≤ δ⁻¹
  rw [norm_inv]
  apply inv_anti₀ hδ
  by_contra hn
  have hsb : s ∈ ball z δ := by rw [mem_ball,dist_comm,dist_eq_norm]; exact lt_of_not_ge hn
  exact hball hsb hs

theorem cauchyTransform_add (μ ν : Measure ℂ) (z : ℂ)
    (hμ : Integrable (fun s : ℂ => (z-s)⁻¹) μ) (hν : Integrable (fun s : ℂ => (z-s)⁻¹) ν) :
    cauchyTransform (μ+ν) z = cauchyTransform μ z + cauchyTransform ν z := integral_add_measure hμ hν

theorem upperArc_cauchy {γ : ℝ → ℂ} (hγ : Measurable γ) {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    cauchyTransform (Energy.upperArc γ a b) z = (1/Real.pi : ℝ) • (∫ t in a..b, (z-γ t)⁻¹) := by
  unfold cauchyTransform Energy.upperArc
  have hk : Measurable (fun s : ℂ => (z-s)⁻¹) := (measurable_const.sub measurable_id).inv
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1/Real.pi),
    integral_map hγ.aemeasurable hk.aestronglyMeasurable,intervalIntegral.integral_of_le hab]

theorem pieceMeasure_kernel_integrable (ps : List Piece) (z : ℂ)
    (hi : ∀ p ∈ ps, Integrable (fun s : ℂ => (z-s)⁻¹) (intervalPieceMeasure p)) :
    Integrable (fun s : ℂ => (z-s)⁻¹) (pieceMeasure ps) := by
  induction ps with
  | nil => simp [pieceMeasure]
  | cons p ps ih => exact (hi p (by simp)).add_measure (ih (fun q hq => hi q (List.mem_cons_of_mem _ hq)))

theorem pieceMeasure_cauchy (ps : List Piece) (z : ℂ)
    (hp : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi)
    (hi : ∀ p ∈ ps, Integrable (fun s : ℂ => (z-s)⁻¹) (intervalPieceMeasure p)) :
    cauchyTransform (pieceMeasure ps) z =
      (ps.map fun p => p.w • (∫ t in p.lo..p.hi, (z-(t : ℂ))⁻¹)).sum := by
  induction ps with
  | nil => simp [pieceMeasure,cauchyTransform]
  | cons p ps ih =>
    have hp' := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hi' := fun q hq => hi q (List.mem_cons_of_mem _ hq)
    have hlist := pieceMeasure_kernel_integrable ps z hi'
    rw [pieceMeasure,cauchyTransform_add _ _ _ (hi p (by simp)) hlist,
      intervalPiece_cauchy p (hp p (by simp)).1 (hp p (by simp)).2,ih hp' hi']
    rfl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.pieceMeasure_cauchy
