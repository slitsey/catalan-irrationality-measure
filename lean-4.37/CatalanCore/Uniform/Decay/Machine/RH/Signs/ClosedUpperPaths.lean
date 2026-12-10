module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape.Paths
public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

/-- The positive phase region, allowing its real boundary. -/
def positiveClosedUpper (G : ℂ → ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ 0 < G z}

/-- A positive value on the closed upper half plane has a positive relative neighbourhood. -/
theorem positiveClosedUpper_neighborhood {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) {z : ℂ} (hz : z ∈ positiveClosedUpper G) :
    ∃ r : ℝ, 0 < r ∧ ball z r ∩ {w | 0 ≤ w.im} ⊆ positiveClosedUpper G := by
  obtain ⟨r, hr, hb⟩ := Metric.continuousWithinAt_iff.mp (hc z hz.1) (G z / 2) (by linarith [hz.2])
  refine ⟨r, hr, ?_⟩
  intro w hw
  have hh := hb hw.2 hw.1
  rw [Real.dist_eq] at hh
  have hl := (abs_lt.mp hh).1
  exact ⟨hw.2, by linarith [hz.2]⟩

/-- The closure of a reachable positive region remains in the closed upper half plane. -/
theorem closure_reachable_closedUpper {G : ℂ → ℝ} {p : ℂ} :
    closure {z | LipJoined (positiveClosedUpper G) p z} ⊆ {z | 0 ≤ z.im} := by
  apply closure_minimal
  · intro z hz
    exact hz.target.1
  · exact isClosed_le continuous_const Complex.continuous_im

/-- At a positive point in the closure, every sufficiently near upper point is reachable. -/
theorem reachable_closedUpper_neighborhood {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) {p z : ℂ}
    (hz : z ∈ closure {w | LipJoined (positiveClosedUpper G) p w}) (hpos : 0 < G z) :
    ∃ r : ℝ, 0 < r ∧ ball z r ∩ {w | 0 ≤ w.im} ⊆
      {w | LipJoined (positiveClosedUpper G) p w} := by
  have hzim := closure_reachable_closedUpper hz
  obtain ⟨r, hr, hb⟩ := positiveClosedUpper_neighborhood hc ⟨hzim, hpos⟩
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz r hr
  have hwb : w ∈ ball z r := by simpa only [Metric.mem_ball, dist_comm] using hwz
  refine ⟨r, hr, ?_⟩
  intro v hv
  have hconv : Convex ℝ (ball z r ∩ {w : ℂ | 0 ≤ w.im}) :=
    (convex_ball z r).inter (convex_halfSpace_im_ge 0)
  exact hw.trans ((convex_lipJoined hconv ⟨hwb, hw.target.1⟩ hv).mono hb)

/-- A positive point in that closure belongs to the reachable region itself. -/
theorem reachable_closedUpper_of_closure {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) {p z : ℂ}
    (hz : z ∈ closure {w | LipJoined (positiveClosedUpper G) p w}) (hpos : 0 < G z) :
    LipJoined (positiveClosedUpper G) p z := by
  obtain ⟨r, hr, hb⟩ := reachable_closedUpper_neighborhood hc hz hpos
  exact hb ⟨mem_ball_self hr, closure_reachable_closedUpper hz⟩

/-- Above the axis, a positive closure point is an interior point of the closure. -/
theorem mem_interior_reachable_closure {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) {p z : ℂ}
    (hz : z ∈ closure {w | LipJoined (positiveClosedUpper G) p w})
    (hpos : 0 < G z) (him : 0 < z.im) :
    z ∈ interior (closure {w | LipJoined (positiveClosedUpper G) p w}) := by
  obtain ⟨r, hr, hb⟩ := reachable_closedUpper_neighborhood hc hz hpos
  apply mem_interior_iff_mem_nhds.mpr
  have hs : ball z r ∩ {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
    inter_mem (ball_mem_nhds z hr)
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)
  exact mem_of_superset hs (fun w hw => subset_closure (hb ⟨hw.1, show 0 ≤ w.im from le_of_lt hw.2⟩))
end CatalanCore.Uniform.Decay.Machine.RH


