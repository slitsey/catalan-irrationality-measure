module

public import CatalanCore.Uniform.Decay.Class.CurveSignData
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter Set
open scoped Topology

private theorem analytic_real_locally_constant_of_max {W : ℂ → ℂ} {a : ℂ}
    (analytic : AnalyticAt ℂ W a) (maximum : IsLocalMax (fun z => (W z).re) a) :
    ∀ᶠ z in 𝓝 a, (W z).re = (W a).re := by
  have hDeriv : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun w => Complex.exp (W w)) z :=
    analytic.cexp.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hMaximum : IsLocalMax (norm ∘ fun z => Complex.exp (W z)) a := by
    filter_upwards [maximum] with z hz
    simpa only [Function.comp_apply, Complex.norm_exp] using Real.exp_le_exp.mpr hz
  filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hDeriv hMaximum] with z hz
  simpa only [Complex.norm_exp, Real.exp_eq_exp] using congrArg norm hz

private theorem localSignedMaximum {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (scale : ℝ) {x : X} (hx : x ∈ curve.interior)
    (maximum : IsLocalMax (fun y => scale * curve.u y) x) :
    ∀ᶠ y in 𝓝 x, scale * curve.u y = scale * curve.u x := by
  obtain ⟨i, hi⟩ := curve.exists_chart hx
  let chart := (curve.chart i).coordinate
  let W : ℂ → ℂ := fun z => (scale : ℂ) * (curve.chart i).primitive z
  have hxTarget := chart.map_source hi
  have hAnalytic : AnalyticAt ℂ W (chart x) :=
    analyticAt_const.mul (curve.primitive_analytic i _ hxTarget)
  have hTarget : ∀ᶠ z in 𝓝 (chart x), z ∈ chart.target :=
    chart.open_target.mem_nhds hxTarget
  have hMaximum : ∀ᶠ z in 𝓝 (chart x),
      scale * curve.u (chart.symm z) ≤ scale * curve.u x := by
    have hInverse : Tendsto chart.symm (𝓝 (chart x)) (𝓝 x) := by
      have raised := chart.continuousAt_symm hxTarget
      change Tendsto chart.symm (𝓝 (chart x)) (𝓝 (chart.symm (chart x))) at raised
      rwa [chart.left_inv hi] at raised
    exact hInverse.eventually maximum
  have hLift : ∀ᶠ z in 𝓝 (chart x), scale * curve.u (chart.symm z) = (W z).re := by
    filter_upwards [hTarget] with z hz
    have hLift := curve.primitive_real i (chart.symm z) (chart.map_target hz)
    change curve.u (chart.symm z) = ((curve.chart i).primitive (chart (chart.symm z))).re at hLift
    rw [hLift, chart.right_inv hz]
    simp [W, Complex.mul_re]
  have hAt : scale * curve.u x = (W (chart x)).re := by
    have hAt := curve.primitive_real i x hi
    change curve.u x = ((curve.chart i).primitive (chart x)).re at hAt
    rw [hAt]
    simp [W, Complex.mul_re]
  have hWMaximum : IsLocalMax (fun z => (W z).re) (chart x) := by
    filter_upwards [hMaximum, hLift] with z hz hLift
    rwa [← hLift, ← hAt]
  have hFlat := analytic_real_locally_constant_of_max hAnalytic hWMaximum
  have hForward : Tendsto chart (𝓝 x) (𝓝 (chart x)) := chart.continuousAt hi
  filter_upwards [chart.open_source.mem_nhds hi, hForward.eventually hFlat] with y hy h
  have hY := curve.primitive_real i y hy
  change curve.u y = ((curve.chart i).primitive (chart y)).re at hY
  have hRe : scale * curve.u y = (W (chart y)).re := by
    rw [hY]
    simp [W, Complex.mul_re]
  exact hRe.trans (h.trans hAt.symm)

private theorem nonpos_of_compact_frontier {X : Type*} [TopologicalSpace X]
    (u : X → ℝ) {D Ω : Set X}
    (domain : IsOpen D) (ambient : IsConnected Ω) (compact : IsCompact (closure D))
    (contained : closure D ⊆ Ω) (continuous : ContinuousOn u Ω)
    (nonconstant : ∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y)
    (flat : ∀ x ∈ Ω, IsLocalMax u x → ∀ᶠ y in 𝓝 x, u y = u x)
    (boundary : EqOn u (fun _ => 0) (frontier D)) : ∀ y ∈ D, u y ≤ 0 := by
  intro p hp
  by_contra hNotNonpositive
  have hPositive : 0 < u p := lt_of_not_ge hNotNonpositive
  have hpClosure : p ∈ closure D := subset_closure hp
  obtain ⟨x, hxClosure, hxMax⟩ :=
    compact.exists_isMaxOn ⟨p, hpClosure⟩ (continuous.mono contained)
  have hxPositive : 0 < u x := hPositive.trans_le (hxMax hpClosure)
  let S : Set Ω := { y | y.val ∈ closure D ∧ u y.val = u x }
  have hClosed : IsClosed S :=
    (isClosed_closure.preimage continuous_subtypeVal).inter
      (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp continuous) continuous_const)
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun y hy => by
    change y.val ∈ closure D ∧ u y.val = u x at hy
    have hD : y.val ∈ D := by
      by_contra hOutside
      have hFrontier : y.val ∈ frontier D := by
        rw [frontier, domain.interior_eq]
        exact ⟨hy.1, hOutside⟩
      exact hxPositive.ne' (hy.2.symm.trans (boundary hFrontier))
    have hLocalMax : IsMaxOn u (closure D) y.val := by
      intro z hz
      exact (hxMax hz).trans_eq hy.2.symm
    have hLocal := hLocalMax.isLocalMax (Filter.mem_of_superset (domain.mem_nhds hD) subset_closure)
    have hVal : Tendsto (Subtype.val : Ω → X) (𝓝 y) (𝓝 y.val) :=
      continuous_subtypeVal.continuousAt
    filter_upwards [hVal.eventually (domain.mem_nhds hD),
      hVal.eventually (flat y.val y.property hLocal)] with z hz hFlat
    exact ⟨subset_closure hz, hFlat.trans hy.2⟩
  have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp ambient.isPreconnected
  have hAll : S = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩
    ⟨⟨x, contained hxClosure⟩, hxClosure, rfl⟩
  obtain ⟨y, hy, z, hz, different⟩ := nonconstant
  have hyS : (⟨y, hy⟩ : Ω) ∈ S := by simp only [hAll, mem_univ]
  have hzS : (⟨z, hz⟩ : Ω) ∈ S := by simp only [hAll, mem_univ]
  change y ∈ closure D ∧ u y = u x at hyS
  change z ∈ closure D ∧ u z = u x at hzS
  exact different (hyS.2.trans hzS.2.symm)

/-- The maximum and minimum principles used in the cut proof. An open
complementary region with compact interior closure and zero frontier has zero
field everywhere. The local maximum law follows from the primitive charts. -/
theorem SolvedMarkedCurve.eqOn_zero_of_compact_frontier {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {D : Set X} (domain : IsOpen D)
    (compact : IsCompact (closure D)) (contained : closure D ⊆ curve.interior)
    (boundary : EqOn curve.u (fun _ => 0) (frontier D)) :
    EqOn curve.u (fun _ => 0) D := by
  have hNonpos := nonpos_of_compact_frontier curve.u domain curve.connected_interior compact
    contained curve.continuous_interior curve.nonconstant
    (fun x hx h => by simpa using localSignedMaximum curve 1 hx (by simpa using h))
    boundary
  have hNegNonconstant : ∃ x ∈ curve.interior, ∃ y ∈ curve.interior,
      -curve.u x ≠ -curve.u y := by
    obtain ⟨x, hx, y, hy, h⟩ := curve.nonconstant
    exact ⟨x, hx, y, hy, fun he => h (neg_injective he)⟩
  have hNegNonpos :=
    nonpos_of_compact_frontier (fun x => -curve.u x) domain curve.connected_interior compact
      contained curve.continuous_interior.neg hNegNonconstant
      (fun x hx h => by simpa using localSignedMaximum curve (-1) hx (by simpa using h))
      (fun _ hx => by simp only [boundary hx, neg_zero])
  intro x hx
  exact le_antisymm (hNonpos x hx) (neg_nonpos.mp (hNegNonpos x hx))

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.eqOn_zero_of_compact_frontier
