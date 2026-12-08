module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ZeroEnd
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Construction

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux Arc

/-- Finite end data before the deck-related pair is selected. -/
structure FiniteEnds (W : ℂ → ℂ) (n : ℕ) where
  point : Fin n → OnePoint ℂ
  exhaustion : ∀ x, MapClusterPt x (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed → x ∈ range point
  height : Fin n → WithTop ℝ
  height_limit : ∀ e, Tendsto (fun q : Upper => ((W q.val).im : WithTop ℝ))
    (comap sphereEmbed (𝓝 (point e)) ⊓ 𝓟 (positiveUpper W)) (𝓝 (height e))
  local_injective : ∀ e, ∃ U ∈ 𝓝 (point e),
    InjOn (fun q : Arc.Locus W => W q.val) {q | sphereEmbed (Arc.locusToHalfPlane q) ∈ U}

private theorem lift_positiveUpper {W : ℂ → ℂ} (s : Seed W) (F : Filter ℝ) :
    Tendsto (liftHalfPlane s) F (𝓟 (positiveUpper W)) := by
  apply tendsto_principal.mpr
  exact Filter.Eventually.of_forall fun t => (maximalLift s t).property.2

theorem FiniteEnds.maximal_end {W : ℂ → ℂ} {n : ℕ} (E : FiniteEnds W n)
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (s : Seed W) :
    ∃ e : Fin n, Tendsto (fun t => sphereEmbed (liftHalfPlane s t))
      (duration s).terminalFilter (𝓝 (E.point e)) := by
  let f := fun t => sphereEmbed (liftHalfPlane s t)
  let F := (duration s).terminalFilter
  have hescape : Tendsto (liftHalfPlane s) F (cocompact Upper ⊓ 𝓟 (positiveUpper W)) :=
    tendsto_inf.mpr ⟨maximalLift_escapes hhol hreg s,lift_positiveUpper s F⟩
  have hc : ContinuousOn f (duration s).interval := by
    rw [duration_interval]
    exact sphereEmbed_continuous.comp_continuousOn
      (liftHalfPlane_continuous (fun z hz => hhol z hz.1) hreg s)
  obtain ⟨x,hx,hlim⟩ := finite_cluster_limit (map f F) (range E.point) (finite_range E.point)
    (fun x hcl => E.exhaustion x (MapClusterPt.of_comp hescape
      (show MapClusterPt x F (sphereEmbed ∘ liftHalfPlane s) from hcl)))
    ((duration s).connected_tails f hc)
  obtain ⟨e,he⟩ := hx
  exact ⟨e,he ▸ hlim⟩

theorem FiniteEnds.maximal_height {W : ℂ → ℂ} {n : ℕ} (E : FiniteEnds W n)
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (s : Seed W) {e : Fin n}
    (hlim : Tendsto (fun t => sphereEmbed (liftHalfPlane s t))
      (duration s).terminalFilter (𝓝 (E.point e))) : (duration s).height = E.height e := by
  let F := (duration s).terminalFilter
  have hp : Tendsto (liftHalfPlane s) F (comap sphereEmbed (𝓝 (E.point e)) ⊓ 𝓟 (positiveUpper W)) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hlim,lift_positiveUpper s F⟩
  have hh := (E.height_limit e).comp hp
  have heq : (fun t : ℝ => (t : WithTop ℝ)) =ᶠ[F]
      (fun t => ((W (liftHalfPlane s t).val).im : WithTop ℝ)) := by
    filter_upwards [(duration s).eventually_interval] with t ht
    rw [duration_interval] at ht
    have hl := congrArg Complex.im (maximalLift_level hW hreg ht)
    simpa [liftHalfPlane] using congrArg (fun r : ℝ => (r : WithTop ℝ)) hl.symm
  exact tendsto_nhds_unique ((duration s).tendsto_height.congr' heq) hh

theorem FiniteEnds.three_seed_assignment {W : ℂ → ℂ} {n : ℕ} (E : FiniteEnds W n)
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (S : ThreeSeeds W I) :
    ∃ f : Fin 3 → Fin n, Function.Injective f ∧
      ∀ k, (duration (S.seed k)).height = E.height (f k) := by
  classical
  have hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z := fun z hz => hhol z hz.1
  choose f hf using fun k => E.maximal_end hhol hreg (S.seed k)
  have hheight : ∀ k, (duration (S.seed k)).height = E.height (f k) :=
    fun k => E.maximal_height hW hreg (S.seed k) (hf k)
  refine ⟨f,?_,hheight⟩
  intro j k he
  by_contra hjk
  have hd : duration (S.seed j) = duration (S.seed k) := by
    apply Duration.height_injective
    rw [hheight j,hheight k,he]
  obtain ⟨U,hU,hUi⟩ := E.local_injective (f j)
  have hlimk : Tendsto (fun t => sphereEmbed (liftHalfPlane (S.seed k) t))
      (duration (S.seed j)).terminalFilter (𝓝 (E.point (f j))) := by rw [hd,he]; exact hf k
  have hjmem := (hf j).eventually hU
  have hkmem := hlimk.eventually hU
  have hjreach : ∀ᶠ t in (duration (S.seed j)).terminalFilter, t ∈ reach (S.seed j) := by
    simpa only [duration_interval] using (duration (S.seed j)).eventually_interval
  have hkreach : ∀ᶠ t in (duration (S.seed j)).terminalFilter, t ∈ reach (S.seed k) := by
    rw [hd]
    simpa only [duration_interval] using (duration (S.seed k)).eventually_interval
  obtain ⟨t,htjU,htkU,htj,htk⟩ := (hjmem.and (hkmem.and (hjreach.and hkreach))).exists
  apply S.maximalLift_ne hW hreg hjk htj htk
  apply hUi
  · simpa [liftHalfPlane,locusToHalfPlane] using htjU
  · simpa [liftHalfPlane,locusToHalfPlane] using htkU
  · change W (maximalLift (S.seed j) t).val = W (maximalLift (S.seed k) t).val
    rw [maximalLift_level hW hreg htj,maximalLift_level hW hreg htk]

theorem FiniteEnds.four_end_height_nonzero {W : ℂ → ℂ} (E : FiniteEnds W 4)
    (hhol : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) (S : ThreeSeeds W I)
    {τ : ℝ} (h2 : E.height 2 = (τ : WithTop ℝ))
    (h3 : E.height 3 = (-τ : ℝ)) : τ ≠ 0 := by
  intro hz
  have hz2 : E.height 2 = 0 := by simpa only [hz,WithTop.coe_zero] using h2
  have hz3 : E.height 3 = 0 := by simpa only [hz,neg_zero,WithTop.coe_zero] using h3
  obtain ⟨f,hfi,hheight⟩ := E.three_seed_assignment hhol hreg S
  have hfn : ∀ k, (f k).val < 2 := by
    intro k
    have hd : (duration (S.seed k)).height ≠ 0 := by
      cases hh : duration (S.seed k) with
      | finite B hB =>
        change (B : WithTop ℝ) ≠ 0
        intro he
        exact (ne_of_gt hB) (WithTop.coe_injective he)
      | infinite => simp [Duration.height]
    have hf2 : f k ≠ 2 := by intro he; apply hd; rw [hheight k,he,hz2]
    have hf3 : f k ≠ 3 := by intro he; apply hd; rw [hheight k,he,hz3]
    have hfv := (f k).isLt
    have h2 : (f k).val ≠ 2 := by intro hh; apply hf2; exact Fin.ext hh
    have h3 : (f k).val ≠ 3 := by intro hh; apply hf3; exact Fin.ext hh
    omega
  let g : Fin 3 → Fin 2 := fun k => ⟨(f k).val,hfn k⟩
  have hgi : Function.Injective g := by
    intro a b hab
    apply hfi
    apply Fin.ext
    have hh := congrArg (fun z : Fin 2 => z.val) hab
    change (f a).val = (f b).val at hh
    exact hh
  have hh := Fintype.card_le_of_injective g hgi
  norm_num at hh

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
