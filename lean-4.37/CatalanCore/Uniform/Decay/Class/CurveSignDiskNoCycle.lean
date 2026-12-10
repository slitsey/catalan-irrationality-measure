module

public import CatalanCore.Uniform.Decay.Class.CurveSignDiskForest
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Filter Metric Set TauCeti
open scoped Topology

private theorem real_primitive_eq_level_on_connected_set {W : ℂ → ℂ} {S : Set ℂ} {p : ℂ} {value : ℝ}
    (analytic : AnalyticOnNhd ℂ W S) (connected : IsPreconnected S) (hp : p ∈ S)
    (locallyAtLevel : ∀ᶠ z in 𝓝 p, (W z).re = value) : ∀ z ∈ S, (W z).re = value := by
  have atPoint : (W p).re = value := mem_of_mem_nhds locallyAtLevel
  have expAnalytic : AnalyticOnNhd ℂ (fun z => Complex.exp (W z)) S :=
    fun z hz => (analytic z hz).cexp
  have expDifferentiable : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun w => Complex.exp (W w)) z :=
    (expAnalytic p hp).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have expMaximum : IsLocalMax (norm ∘ fun z => Complex.exp (W z)) p := by
    filter_upwards [locallyAtLevel] with z hz
    simp only [Function.comp_apply, Complex.norm_exp, hz, atPoint, le_rfl]
  have expLocal := Complex.eventually_eq_of_isLocalMax_norm expDifferentiable expMaximum
  have expConstant := expAnalytic.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) connected hp expLocal
  intro z hz
  simpa only [Complex.norm_exp, Real.exp_eq_exp, atPoint] using
    congrArg (fun w : ℂ => ‖w‖) (expConstant hz)

/-- An exact nonconstant normalized primitive has no nonempty open zero
region. Real zero germs propagate through the analytic coordinate charts. -/
theorem SolvedMarkedCurve.no_open_level_region {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (value : ℝ) {D : Set X} (openD : IsOpen D) (nonempty : D.Nonempty)
    (contained : D ⊆ curve.interior) (atLevel : EqOn curve.u (fun _ => value) D) : False := by
  let Z : Set X := {z | ∀ᶠ x in 𝓝 z, curve.u x = value}
  let S : Set curve.interior := Subtype.val ⁻¹' Z
  have openS : IsOpen S := isOpen_setOfPred_eventually_nhds.preimage continuous_subtypeVal
  have closedS : IsClosed S := by
    apply isClosed_of_closure_subset
    intro z hz
    obtain ⟨i, hi⟩ := curve.exists_chart z.property
    let chart := (curve.chart i).coordinate
    let W := (curve.chart i).primitive
    have inTarget : chart z.val ∈ chart.target := chart.map_source hi
    obtain ⟨r, hr, ballTarget⟩ :=
      Metric.mem_nhds_iff.mp (chart.open_target.mem_nhds inTarget)
    let B := ball (chart z.val) r
    let U := chart.source ∩ chart ⁻¹' B
    have zInU : z.val ∈ U := ⟨hi, Metric.mem_ball_self hr⟩
    have openU : IsOpen U :=
      chart.continuousOn.isOpen_inter_preimage chart.open_source Metric.isOpen_ball
    have ambientClosure : z.val ∈ closure Z := by
      have memImageClosure : z.val ∈ closure (Subtype.val '' S) := by
        rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image] at hz
        exact hz
      exact closure_mono (image_preimage_subset _ _) memImageClosure
    obtain ⟨y, hyU, hyZ⟩ := mem_closure_iff_nhds.mp ambientClosure U
      (openU.mem_nhds zInU)
    have hySource : y ∈ chart.source := hyU.1
    have hyTarget : chart y ∈ chart.target := chart.map_source hySource
    have inverseLimit : Tendsto chart.symm (𝓝 (chart y)) (𝓝 y) := by
      have cont := chart.continuousAt_symm hyTarget
      change Tendsto chart.symm (𝓝 (chart y)) (𝓝 (chart.symm (chart y))) at cont
      rwa [chart.left_inv hySource] at cont
    have levelNearY : ∀ᶠ w in 𝓝 (chart y), (W w).re = value := by
      have hyLevel : ∀ᶠ x in 𝓝 y, curve.u x = value := hyZ
      filter_upwards [inverseLimit.eventually hyLevel, chart.open_target.mem_nhds hyTarget]
        with w hzW hw
      have hReal := curve.primitive_real i (chart.symm w) (chart.map_target hw)
      change curve.u (chart.symm w) = (W (chart (chart.symm w))).re at hReal
      rw [chart.right_inv hw] at hReal
      exact hReal.symm.trans hzW
    have levelOnBall : ∀ w ∈ B, (W w).re = value :=
      real_primitive_eq_level_on_connected_set
        ((curve.primitive_analytic i).mono ballTarget) isPreconnected_ball hyU.2 levelNearY
    change ∀ᶠ x in 𝓝 z.val, curve.u x = value
    filter_upwards [openU.mem_nhds zInU] with x hx
    exact (curve.primitive_real i x hx.1).trans (levelOnBall _ hx.2)
  have : PreconnectedSpace curve.interior :=
    isPreconnected_iff_preconnectedSpace.mp curve.connected_interior.isPreconnected
  obtain ⟨d, hd⟩ := nonempty
  have dInS : (⟨d, contained hd⟩ : curve.interior) ∈ S := by
    change ∀ᶠ x in 𝓝 d, curve.u x = value
    filter_upwards [openD.mem_nhds hd] with x hx
    exact atLevel hx
  have allS : S = univ := IsClopen.eq_univ ⟨closedS, openS⟩ ⟨_, dInS⟩
  have allAtLevel (x : X) (hx : x ∈ curve.interior) : curve.u x = value := by
    have xInS : (⟨x, hx⟩ : curve.interior) ∈ S := by rw [allS]; exact mem_univ _
    have xLevel : ∀ᶠ y in 𝓝 x, curve.u y = value := xInS
    exact mem_of_mem_nhds xLevel
  obtain ⟨x, hx, y, hy, different⟩ := curve.nonconstant
  exact different ((allAtLevel x hx).trans (allAtLevel y hy).symm)

/-- A nonempty open patch in the bank cannot lie at zero level. -/
theorem SolvedMarkedCurve.no_open_zero_region {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {D : Set X} (openD : IsOpen D) (nonempty : D.Nonempty)
    (contained : D ⊆ curve.interior) (atLevel : EqOn curve.u (fun _ => 0) D) : False :=
  curve.no_open_level_region 0 openD nonempty contained atLevel

/-- An interior level Jordan cycle cannot have its closed filled hull entirely
inside the planar bank. -/
theorem SolvedMarkedCurve.no_interior_level_jordan_cycle {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (coordinates : X ≃ₜ ℂ) {C : Set ℂ}
    (jordan : IsJordanCurve C)
    (contained : coordinates ⁻¹' filledHull C ⊆ curve.interior)
    (boundary : EqOn curve.u (fun _ => 0) (coordinates ⁻¹' C)) : False := by
  have openInside : IsOpen (filledHull C \ C) := jordan.isCompact.isClosed.isOpen_filledHull_sdiff
  obtain ⟨z, hz⟩ := jordan.nonempty_filledHull_sdiff
  have nonempty : (coordinates ⁻¹' (filledHull C \ C)).Nonempty := ⟨coordinates.symm z, by simpa using hz⟩
  exact curve.no_open_zero_region (openInside.preimage coordinates.continuous) nonempty
    (fun _ hx => contained hx.1) (curve.jordanInside_eq_zero coordinates jordan contained boundary)

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.no_open_level_region
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.no_open_zero_region
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.no_interior_level_jordan_cycle

