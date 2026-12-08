module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Seed

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

/-- Three distinct positive inverse germs, all tending to the same cubic tip. -/
structure ThreeSeeds (W : ℂ → ℂ) (c : ℂ) where
  seed : Fin 3 → Seed W
  tip : ∀ k, Tendsto (fun t => ((seed k).map t).val) (𝓝[Ioi 0] 0) (𝓝 c)
  distinct : ∀ j k, j ≠ k → ∀ t ∈ Ioo 0 (min (seed j).radius (seed k).radius),
    (seed j).map t ≠ (seed k).map t

/-- The order-three zero produces three distinct seeds with parameter Im W. -/
theorem exists_threeSeeds {W : ℂ → ℂ} {c : ℂ} (hc : 0 < c.im)
    (hW : AnalyticAt ℂ W c) (hord : analyticOrderAt W c = 3) :
    Nonempty (ThreeSeeds W c) := by
  classical
  obtain ⟨e, he, he0, hlocal⟩ := cubic_coordinate hW hord
  obtain ⟨v, hv, hv3⟩ := three_cube_directions
  have hs := fun k => seed_of_cubic_coordinate hc (hv3 k) e he he0 hlocal
  choose s hstip hscoord using hs
  refine ⟨⟨s, hstip, ?_⟩⟩
  intro j k hjk t ht heq
  apply hjk
  apply hv
  apply mul_right_cancel₀ (show (cubeScale t : ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (ne_of_gt (cubeScale_pos ht.1)))
  rw [← hscoord j t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
    ← hscoord k t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, heq]

/-- The maximal lift keeps the original tip limit. -/
theorem maximalLift_tip {W : ℂ → ℂ}
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) {c : ℂ}
    (htip : Tendsto (fun t => (s.map t).val) (𝓝[Ioi 0] 0) (𝓝 c)) :
    Tendsto (fun t => (maximalLift s t).val) (𝓝[Ioi 0] 0) (𝓝 c) := by
  have heq : (fun t => (s.map t).val) =ᶠ[𝓝[Ioi 0] 0]
      (fun t => (maximalLift s t).val) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds s.radius_pos)] with t ht0 htr
    exact congrArg Subtype.val (maximalLift_eq hW hreg (initialPrefix s) ⟨ht0, htr⟩).symm
  exact htip.congr' heq

#print axioms exists_threeSeeds
#print axioms maximalLift_tip

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
