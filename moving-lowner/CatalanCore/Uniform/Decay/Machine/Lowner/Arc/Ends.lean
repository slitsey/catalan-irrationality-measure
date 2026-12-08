module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Duration

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

def positiveHalfPlane (W : ℂ → ℂ) : Set HalfPlane := {q | q.val ∈ PositiveLocus W}

def locusToHalfPlane {W : ℂ → ℂ} (q : Locus W) : HalfPlane := ⟨q.val, q.property.1⟩

/-- Boundary data for the positive level locus in a compact Hausdorff completion.
Exhaustion is expressed for filters leaving every compact set. -/
structure Ends (W : ℂ → ℂ) (X : Type*) [TopologicalSpace X] where
  embed : HalfPlane → X
  continuous_embed : Continuous embed
  point : Fin 3 → X
  point_injective : Function.Injective point
  exhaustion : ∀ x, MapClusterPt x
    (cocompact HalfPlane ⊓ 𝓟 (positiveHalfPlane W)) embed → x ∈ range point
  height : Fin 3 → WithTop ℝ
  height_limit : ∀ e, Tendsto (fun q : HalfPlane => ((W q.val).im : WithTop ℝ))
    (Filter.comap embed (𝓝 (point e)) ⊓ 𝓟 (positiveHalfPlane W)) (𝓝 (height e))
  local_injective : ∀ e, ∃ U ∈ 𝓝 (point e),
    Set.InjOn (fun q : Locus W => W q.val) {q | embed (locusToHalfPlane q) ∈ U}

theorem liftHalfPlane_continuous {W : ℂ → ℂ}
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (s : Seed W) :
    ContinuousOn (liftHalfPlane s) (reach s) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply ((IsInducing.subtypeVal (t := {z : ℂ | 0 < z.im})).continuousAt_iff
    (f := liftHalfPlane s) (x := t)).mpr
  change ContinuousAt (fun t => (maximalLift s t).val) t
  exact continuousAt_subtypeVal.comp
    ((maximalLift_continuous hW hreg s).continuousAt ((isOpen_reach s).mem_nhds ht))

theorem liftHalfPlane_positive {W : ℂ → ℂ} (s : Seed W) (F : Filter ℝ) :
    Tendsto (liftHalfPlane s) F (𝓟 (positiveHalfPlane W)) := by
  apply tendsto_principal.mpr
  exact Filter.Eventually.of_forall fun t => (maximalLift s t).property

/-- Each maximal inverse germ converges to one of the finitely many ends. -/
theorem maximalLift_end {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (E : Ends W X)
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (s : Seed W) :
    ∃ e : Fin 3, Tendsto (fun t => E.embed (liftHalfPlane s t))
      (duration s).terminalFilter (𝓝 (E.point e)) := by
  let f := fun t => E.embed (liftHalfPlane s t)
  let F := (duration s).terminalFilter
  have hescape : Tendsto (liftHalfPlane s) F
      (cocompact HalfPlane ⊓ 𝓟 (positiveHalfPlane W)) :=
    tendsto_inf.mpr ⟨maximalLift_escapes hhol hreg s, liftHalfPlane_positive s F⟩
  have hc : ContinuousOn f (duration s).interval := by
    rw [duration_interval]
    exact E.continuous_embed.comp_continuousOn
      (liftHalfPlane_continuous (fun z hz => hhol z hz.1) hreg s)
  obtain ⟨x, hx, hlim⟩ := finite_cluster_limit (Filter.map f F) (range E.point)
    (Set.finite_range E.point) (fun x hcl => E.exhaustion x
      (MapClusterPt.of_comp hescape
        (show MapClusterPt x F (E.embed ∘ liftHalfPlane s) from hcl)))
    ((duration s).connected_tails f hc)
  obtain ⟨e, he⟩ := hx
  exact ⟨e, he ▸ hlim⟩

/-- The end height equals the maximal duration; it cannot depend on the germ. -/
theorem maximalLift_end_height {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
    (E : Ends W X)
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) {e : Fin 3}
    (hlim : Tendsto (fun t => E.embed (liftHalfPlane s t))
      (duration s).terminalFilter (𝓝 (E.point e))) :
    (duration s).height = E.height e := by
  let F := (duration s).terminalFilter
  have hp : Tendsto (liftHalfPlane s) F
      (Filter.comap E.embed (𝓝 (E.point e)) ⊓ 𝓟 (positiveHalfPlane W)) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hlim, liftHalfPlane_positive s F⟩
  have hh := (E.height_limit e).comp hp
  have heq : (fun t : ℝ => (t : WithTop ℝ)) =ᶠ[F]
      (fun t => ((W (liftHalfPlane s t).val).im : WithTop ℝ)) := by
    filter_upwards [(duration s).eventually_interval] with t ht
    rw [duration_interval] at ht
    have hl := congrArg Complex.im (maximalLift_level hW hreg ht)
    simpa [liftHalfPlane] using congrArg (fun r : ℝ => (r : WithTop ℝ)) hl.symm
  exact tendsto_nhds_unique ((duration s).tendsto_height.congr' heq) hh

#print axioms maximalLift_end
#print axioms maximalLift_end_height

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc



