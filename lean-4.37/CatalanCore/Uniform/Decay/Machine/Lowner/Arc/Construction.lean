module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Ends
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Distinct

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- A simple level arc from the cubic tip to a prescribed boundary end. -/
structure LevelArc {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
    (c : ℂ) (E : Ends W X) (e : Fin 3) where
  duration : Duration
  map : ℝ → Locus W
  continuous : ContinuousOn map duration.interval
  level : ∀ t ∈ duration.interval, W (map t).val = (t : ℂ) * Complex.I
  tip : Tendsto (fun t => (map t).val) (𝓝[Ioi 0] 0) (𝓝 c)
  end_limit : Tendsto (fun t => E.embed (locusToHalfPlane (map t)))
    duration.terminalFilter (𝓝 (E.point e))
  height_eq : duration.height = E.height e

/-- The three germs must reach three different ends. -/
theorem three_end_assignment {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (E : Ends W X)
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (S : ThreeSeeds W c) :
    ∃ f : Fin 3 → Fin 3, Function.Bijective f ∧
      ∀ k, Tendsto (fun t => E.embed (liftHalfPlane (S.seed k) t))
        (duration (S.seed k)).terminalFilter (𝓝 (E.point (f k))) := by
  classical
  have hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z := fun z hz => hhol z hz.1
  choose f hf using fun k => maximalLift_end E hhol hreg (S.seed k)
  have hinj : Function.Injective f := by
    intro j k hends
    by_contra hjk
    have hd : duration (S.seed j) = duration (S.seed k) := by
      apply Duration.height_injective
      rw [maximalLift_end_height E hW hreg (S.seed j) (hf j),
        maximalLift_end_height E hW hreg (S.seed k) (hf k), hends]
    obtain ⟨U, hU, hUi⟩ := E.local_injective (f j)
    have hlimk : Tendsto (fun t => E.embed (liftHalfPlane (S.seed k) t))
        (duration (S.seed j)).terminalFilter (𝓝 (E.point (f j))) := by
      rw [hd, hends]
      exact hf k
    have hjmem := (hf j).eventually hU
    have hkmem := hlimk.eventually hU
    have hjreach : ∀ᶠ t in (duration (S.seed j)).terminalFilter, t ∈ reach (S.seed j) := by
      simpa only [duration_interval] using (duration (S.seed j)).eventually_interval
    have hkreach : ∀ᶠ t in (duration (S.seed j)).terminalFilter, t ∈ reach (S.seed k) := by
      rw [hd]
      simpa only [duration_interval] using (duration (S.seed k)).eventually_interval
    obtain ⟨t, htjU, htkU, htj, htk⟩ :=
      (hjmem.and (hkmem.and (hjreach.and hkreach))).exists
    apply S.maximalLift_ne hW hreg hjk htj htk
    apply hUi
    · simpa [liftHalfPlane, locusToHalfPlane] using htjU
    · simpa [liftHalfPlane, locusToHalfPlane] using htkU
    · change W (maximalLift (S.seed j) t).val = W (maximalLift (S.seed k) t).val
      rw [maximalLift_level hW hreg htj, maximalLift_level hW hreg htk]
  exact ⟨f, ⟨hinj, Finite.surjective_of_injective hinj⟩, hf⟩

/-- A holomorphic phase with one cubic tip and three regular positive ends has
one positive level arc from the tip to each end. -/
theorem exists_levelArc {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (E : Ends W X)
    (hc : 0 < c.im) (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hord : analyticOrderAt W c = 3)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) :
    ∀ e : Fin 3, Nonempty (LevelArc c E e) := by
  obtain ⟨S⟩ := exists_threeSeeds hc (hhol c hc) hord
  obtain ⟨f, hf, hlim⟩ := three_end_assignment E hhol hreg S
  intro e
  obtain ⟨k, hk⟩ := hf.surjective e
  subst e
  have hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z := fun z hz => hhol z hz.1
  refine ⟨⟨duration (S.seed k), maximalLift (S.seed k), ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [duration_interval]
    exact maximalLift_continuous hW hreg (S.seed k)
  · intro t ht
    rw [duration_interval] at ht
    exact maximalLift_level hW hreg ht
  · exact maximalLift_tip hW hreg (S.seed k) (S.tip k)
  · simpa [liftHalfPlane, locusToHalfPlane] using hlim k
  · exact maximalLift_end_height E hW hreg (S.seed k) (hlim k)

/-- The imaginary-height parameter makes each level arc simple. -/
theorem LevelArc.map_injOn {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    {E : Ends W X} {e : Fin 3} (A : LevelArc c E e) :
    Set.InjOn A.map A.duration.interval := by
  intro t ht u hu heq
  have hl : (t : ℂ) * Complex.I = (u : ℂ) * Complex.I := by
    rw [← A.level t ht, ← A.level u hu, heq]
  simpa using congrArg Complex.im hl

/-- The odd deck symmetry also makes the projected physical arc simple. -/
theorem LevelArc.project_injOn {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
    {E : Ends W X} {e : Fin 3} (A : LevelArc c E e) {ξ η : ℝ} (hη : η ≠ 0)
    (hodd : ∀ w : UpperHalfPlane, W (deck w) = -W w) :
    Set.InjOn (fun t => project ξ η ⟨(A.map t).val, (A.map t).property.1⟩)
      A.duration.interval := by
  intro t ht u hu heq
  apply A.map_injOn ht hu
  exact project_injOn_positive hη hodd (Set.mem_univ _) (Set.mem_univ _) heq

#print axioms three_end_assignment
#print axioms exists_levelArc
#print axioms LevelArc.project_injOn

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


