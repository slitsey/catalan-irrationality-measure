module

public import CatalanCore.Uniform.Decay.Class.CurveSignPhaseGeometry
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter Set
open scoped BigOperators Topology

/-- The phase cannot have another zero arbitrarily close to an interior
point, because its analytic order in the actual chart is finite. -/
theorem SolvedMarkedCurve.eventually_phase_zero_eq {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {x : X} (inside : x ∈ curve.interior) :
    ∀ᶠ y in 𝓝 x, curve.phase y = 0 → y = x := by
  obtain ⟨i, hx⟩ := curve.exists_chart inside
  let chart := (curve.chart i).coordinate
  let F := fun z => curve.phase (chart.symm z)
  have atX : AnalyticAt ℂ F (chart x) := curve.phase_analytic i _ (chart.map_source hx)
  have finiteOrder : analyticOrderAt F (chart x) ≠ ⊤ := curve.phaseOrderInChart_ne_top i hx
  obtain ⟨n, order⟩ := ENat.ne_top_iff_exists.mp finiteOrder
  obtain ⟨g, analyticG, nonzeroG, factor⟩ := atX.analyticOrderAt_eq_natCast.mp order.symm
  have zeros : ∀ᶠ z in 𝓝 (chart x), F z = 0 → z = chart x := by
    filter_upwards [factor, analyticG.continuousAt.eventually_ne nonzeroG] with z fact nz hz
    by_contra ne
    rw [fact, smul_eq_mul] at hz
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ne)) nz hz
  have chartLimit : Tendsto chart (𝓝 x) (𝓝 (chart x)) := (chart.continuousAt hx).tendsto
  filter_upwards [chartLimit.eventually zeros, chart.open_source.mem_nhds hx] with y only hy hzero
  have whereY : F (chart y) = 0 := by
    change curve.phase (chart.symm (chart y)) = 0
    rwa [chart.left_inv hy]
  have coordinates := only whereY
  rw [← chart.left_inv hy, ← chart.left_inv hx, coordinates]

/-- A compact truncation confined to the interior contains only finitely
many phase zeros. The finite list follows from analytic isolation. -/
theorem SolvedMarkedCurve.finite_phaseZeros_in_compact {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {K : Set X} (compact : IsCompact K)
    (internal : K ⊆ curve.interior) : (K ∩ curve.phaseZeros).Finite := by
  classical
  let U : X → Set X := fun x => {y | curve.phase y = 0 → y = x}
  obtain ⟨cover, covers⟩ := compact.elim_nhds_subcover' (fun x _ => U x)
    (fun x hx => curve.eventually_phase_zero_eq (internal hx))
  refine (cover.finite_toSet.image (fun x : K => x.val)).subset ?_
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (covers hx.1)
  obtain ⟨inCover, inU⟩ := mem_iUnion.mp hj
  exact ⟨j, inCover, (inU hx.2.2).symm⟩

/-- An actual interior phase zero has strictly positive finite multiplicity. -/
theorem SolvedMarkedCurve.phaseOrder_pos_of_mem_phaseZeros {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {x : X} (zero : x ∈ curve.phaseZeros) :
    0 < curve.phaseOrder x := by
  obtain ⟨i, hx⟩ := curve.exists_chart zero.1
  let chart := (curve.chart i).coordinate
  have analytic := curve.phase_analytic i _ (chart.map_source hx)
  have vanish : curve.phase (chart.symm (chart x)) = 0 := by
    rw [chart.left_inv hx]
    exact zero.2
  rw [curve.phaseOrder_eq_of_chart i hx]
  exact ENat.toNat_pos (analytic.analyticOrderAt_ne_zero.mpr vanish) (curve.phaseOrderInChart_ne_top i hx)

/-- Once the normalized boundary winding equals the total phase order,
matching that count exhausts the marked zeros on the full bank. -/
theorem SolvedMarkedCurve.phaseZeros_eq_of_winding_order_sum {X : Type*} [TopologicalSpace X]
    [DecidableEq X] (curve : SolvedMarkedCurve X) {K : Set X}
    (compact : IsCompact K) (internal : K ⊆ curve.interior)
    (truncation : curve.phaseZeros ⊆ K)
    (marks : Finset X) (marksZero : ∀ v ∈ marks, v ∈ curve.phaseZeros)
    (sameTotal : (∑ x ∈ marks, curve.phaseOrder x) =
      ∑ x ∈ (curve.finite_phaseZeros_in_compact compact internal).toFinset, curve.phaseOrder x) :
    curve.phaseZeros = (↑marks : Set X) := by
  classical
  let all := (curve.finite_phaseZeros_in_compact compact internal).toFinset
  have allZeros : (↑all : Set X) = curve.phaseZeros := by
    dsimp only [all]
    rw [Set.Finite.coe_toFinset, inter_eq_right.mpr truncation]
  have contains : marks ⊆ all := by
    intro x hx
    have h : x ∈ (↑all : Set X) := allZeros.symm ▸ marksZero x hx
    exact h
  have equal : marks = all := by
    apply Finset.eq_of_subset_of_card_le contains
    by_contra! size
    have missing : (all \ marks).Nonempty := by
      obtain ⟨x, hx, hmark⟩ := Finset.exists_mem_notMem_of_card_lt_card size
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hmark⟩⟩
    obtain ⟨x, hx⟩ := missing
    have xAll : x ∈ (↑all : Set X) := (Finset.mem_sdiff.mp hx).1
    have order := curve.phaseOrder_pos_of_mem_phaseZeros (allZeros ▸ xAll)
    have upper : curve.phaseOrder x ≤ ∑ z ∈ all \ marks, curve.phaseOrder z :=
      Finset.single_le_sum (fun z _ => Nat.zero_le (curve.phaseOrder z)) hx
    have partition := Finset.sum_sdiff (f := curve.phaseOrder) contains
    change (∑ x ∈ marks, curve.phaseOrder x) = ∑ x ∈ all, curve.phaseOrder x at sameTotal
    omega
  rw [equal, allZeros]

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.phaseZeros_eq_of_winding_order_sum
