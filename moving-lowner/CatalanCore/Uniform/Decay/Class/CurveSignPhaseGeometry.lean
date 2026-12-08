module

public import CatalanCore.Uniform.Decay.Class.CurveSignLocalBinding
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter Set
open scoped Topology

/-- The phase has finite order in every actual interior coordinate. Infinite
phase order would give infinite order of the actual differential. -/
theorem SolvedMarkedCurve.phaseOrderInChart_ne_top {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (i : Fin curve.chartCount) {x : X}
    (hx : x ∈ (curve.chart i).coordinate.source) :
    curve.phaseOrderInChart i x ≠ ⊤ := by
  let chart := (curve.chart i).coordinate
  let W := (curve.chart i).primitive
  let phase := fun z => curve.phase (chart.symm z)
  let projection := fun z => curve.projection (chart.symm z)
  have differential : deriv W =ᶠ[𝓝 (chart x)] (phase * deriv projection) := by
    filter_upwards [chart.open_target.mem_nhds (chart.map_source hx)] with z hz
    exact curve.differential i z hz
  intro infinite
  have phaseTop : analyticOrderAt phase (chart x) = ⊤ := infinite
  exact curve.differentialOrderInChart_ne_top i hx
    ((analyticOrderAt_congr differential).trans (analyticOrderAt_mul_eq_top_of_left phaseTop))

/-- Two of the marked normalized charts give the same multiplicity at their
common point. The two analytic transitions are local inverses. -/
theorem SolvedMarkedCurve.phaseOrderInChart_eq_of_overlap {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (i j : Fin curve.chartCount) {x : X}
    (hi : x ∈ (curve.chart i).coordinate.source)
    (hj : x ∈ (curve.chart j).coordinate.source) :
    curve.phaseOrderInChart i x = curve.phaseOrderInChart j x := by
  let ci := (curve.chart i).coordinate
  let cj := (curve.chart j).coordinate
  let forward := fun z => cj (ci.symm z)
  let backward := fun z => ci (cj.symm z)
  have forwardPoint : forward (ci x) = cj x := by
    change cj (ci.symm (ci x)) = cj x
    rw [ci.left_inv hi]
  have targetI : ci x ∈ ci.target := ci.map_source hi
  have targetJ : cj x ∈ cj.target := cj.map_source hj
  have intoJ : ci.symm (ci x) ∈ cj.source := by rwa [ci.left_inv hi]
  have intoI : cj.symm (cj x) ∈ ci.source := by rwa [cj.left_inv hj]
  have forwardAnalytic : AnalyticAt ℂ forward (ci x) :=
    curve.transition_analytic i j _ ⟨targetI, intoJ⟩
  have backwardAnalytic : AnalyticAt ℂ backward (forward (ci x)) := by
    rw [forwardPoint]
    exact curve.transition_analytic j i _ ⟨targetJ, intoI⟩
  have inverseLimit : Tendsto ci.symm (𝓝 (ci x)) (𝓝 x) := by
    have h := ci.continuousAt_symm targetI
    change Tendsto ci.symm (𝓝 (ci x)) (𝓝 (ci.symm (ci x))) at h
    rwa [ci.left_inv hi] at h
  have overlap : ∀ᶠ z in 𝓝 (ci x), z ∈ ci.target ∧ ci.symm z ∈ cj.source := by
    filter_upwards [ci.open_target.mem_nhds targetI,
      inverseLimit.eventually (cj.open_source.mem_nhds hj)] with z hz hz'
    exact ⟨hz, hz'⟩
  have inverse : backward ∘ forward =ᶠ[𝓝 (ci x)] id := by
    filter_upwards [overlap] with z hz
    change ci (cj.symm (cj (ci.symm z))) = z
    rw [cj.left_inv hz.2, ci.right_inv hz.1]
  have transitionDerivative : deriv forward (ci x) ≠ 0 := by
    have chain := (backwardAnalytic.differentiableAt.hasDerivAt.comp (ci x)
      forwardAnalytic.differentiableAt.hasDerivAt).deriv
    intro zero
    have h := inverse.deriv_eq
    rw [chain, zero, mul_zero, deriv_id] at h
    exact zero_ne_one h
  let phaseI := fun z => curve.phase (ci.symm z)
  let phaseJ := fun z => curve.phase (cj.symm z)
  have phaseTransition : phaseI =ᶠ[𝓝 (ci x)] phaseJ ∘ forward := by
    filter_upwards [overlap] with z hz
    change curve.phase (ci.symm z) = curve.phase (cj.symm (cj (ci.symm z)))
    rw [cj.left_inv hz.2]
  change analyticOrderAt phaseI (ci x) = analyticOrderAt phaseJ (cj x)
  rw [analyticOrderAt_congr phaseTransition,
    analyticOrderAt_comp_of_deriv_ne_zero forwardAnalytic transitionDerivative, forwardPoint]

/-- The globally read phase multiplicity agrees with the order in any of the
actual charts at the point. -/
theorem SolvedMarkedCurve.phaseOrder_eq_of_chart {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (i : Fin curve.chartCount) {x : X}
    (hx : x ∈ (curve.chart i).coordinate.source) :
    curve.phaseOrder x = (curve.phaseOrderInChart i x).toNat := by
  classical
  have interior : x ∈ curve.interior := by
    rw [← curve.chart_cover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  rw [SolvedMarkedCurve.phaseOrder, dite_eq_left interior]
  exact congrArg ENat.toNat (curve.phaseOrderInChart_eq_of_overlap _ i
    (Classical.choose_spec (curve.exists_chart interior)) hx)

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.phaseOrderInChart_ne_top
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.phaseOrderInChart_eq_of_overlap
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.phaseOrder_eq_of_chart

