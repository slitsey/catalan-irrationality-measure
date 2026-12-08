module

public import CatalanCore.Uniform.Decay.Class.CurveSignDiskNoCycle
public import CatalanCore.Uniform.Decay.Class.CurveSignLocalGerm
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter Metric Set
open scoped Topology

/-- The true differential has finite order in every actual interior chart of
a nonconstant solved bank. An infinite order would force an open level patch. -/
theorem SolvedMarkedCurve.differentialOrderInChart_ne_top {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (i : Fin curve.chartCount) {x : X}
    (hx : x ∈ (curve.chart i).coordinate.source) :
    curve.differentialOrderInChart i x ≠ ⊤ := by
  let chart := (curve.chart i).coordinate
  let W := (curve.chart i).primitive
  intro infinite
  have vanishing : ∀ᶠ z in 𝓝 (chart x), deriv W z = 0 :=
    analyticOrderAt_eq_top.mp infinite
  have regular : ∀ᶠ z in 𝓝 (chart x), z ∈ chart.target ∧ deriv W z = 0 := by
    filter_upwards [chart.open_target.mem_nhds (chart.map_source hx), vanishing] with z hz hv
    exact ⟨hz, hv⟩
  obtain ⟨r, hr, nearby⟩ := Metric.mem_nhds_iff.mp regular
  let B := ball (chart x) r
  let U := chart.source ∩ chart ⁻¹' B
  have inU : x ∈ U := ⟨hx, Metric.mem_ball_self hr⟩
  have openU : IsOpen U :=
    chart.continuousOn.isOpen_inter_preimage chart.open_source Metric.isOpen_ball
  have inside : U ⊆ curve.interior := by
    intro y hy
    rw [← curve.chart_cover]
    exact mem_iUnion.mpr ⟨i, hy.1⟩
  have differentiableW : DifferentiableOn ℂ W B := fun z hz =>
    (curve.primitive_analytic i z (nearby hz).1).differentiableAt.differentiableWithinAt
  obtain ⟨constant, fixed⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    isPreconnected_ball differentiableW (fun z hz => (nearby hz).2)
  have level : EqOn curve.u (fun _ => constant.re) U := by
    intro y hy
    have h := curve.primitive_real i y hy.1
    change curve.u y = (W (chart y)).re at h
    rw [fixed (chart y) hy.2] at h
    exact h
  exact curve.no_open_level_region constant.re openU ⟨x, inU⟩ inside level

/-- Every marked interior coordinate has the local power chart for its actual
differential order. The finite exponent follows from nonconstancy. -/
theorem SolvedMarkedCurve.local_power_chart {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (i : Fin curve.chartCount) {x : X}
    (hx : x ∈ (curve.chart i).coordinate.source) :
    let chart := (curve.chart i).coordinate
    let W := (curve.chart i).primitive
    ∃ m : ℕ, curve.differentialOrderInChart i x = m ∧
      ∃ e : OpenPartialHomeomorph ℂ ℂ, chart x ∈ e.source ∧ e (chart x) = 0 ∧
        ∀ᶠ z in 𝓝 (chart x), W z - W (chart x) = e z ^ (m + 1) := by
  have finite := curve.differentialOrderInChart_ne_top i hx
  have order := (ENat.natCast_toNat finite).symm
  exact ⟨_, order, analytic_level_power_chart
    (curve.primitive_analytic i _ ((curve.chart i).coordinate.map_source hx)) order⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.differentialOrderInChart_ne_top
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.local_power_chart

