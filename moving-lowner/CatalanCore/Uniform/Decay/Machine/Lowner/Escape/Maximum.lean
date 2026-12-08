module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape.Paths
public import CatalanCore.Carried.WeakLaplacian.MeasureTheory.Integral.SubMeanValue
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

open Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped NNReal

def positiveUpper (G : ℂ → ℝ) : Set ℂ := {z | 0 < z.im ∧ 0 < G z}

theorem positiveUpper_open {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) : IsOpen (positiveUpper G) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hi : {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz.1
  have hclosed : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 z := mem_of_superset hi (by
    intro w hw
    change 0 < w.im at hw
    exact hw.le)
  have hg : ContinuousAt G z := (hc z hz.1.le).continuousAt hclosed
  exact inter_mem hi (hg.preimage_mem_nhds (Ioi_mem_nhds hz.2))

theorem closure_upper {G : ℂ → ℝ} {p : ℂ} :
    closure {z | LipJoined (positiveUpper G) p z} ⊆ {z | 0 ≤ z.im} := by
  apply closure_minimal
  · intro z hz
    exact hz.target.1.le
  · exact isClosed_le continuous_const Complex.continuous_im

theorem positive_of_closure {G : ℂ → ℝ} (hb : ∀ x : ℝ, G (x : ℂ) ≤ 0)
    {p z : ℂ} (hz : z ∈ closure {w | LipJoined (positiveUpper G) p w}) (hg : 0 < G z) :
    z ∈ positiveUpper G := by
  refine ⟨lt_of_le_of_ne (closure_upper hz) ?_, hg⟩
  intro he
  have hzreal : z = (z.re : ℂ) := by apply Complex.ext <;> simp_all
  have := hb z.re
  rw [← hzreal] at this
  linarith

theorem positivePart_submean {G : ℂ → ℝ}
    (hh : HarmonicOnNhd G (positiveUpper G)) {z : ℂ}
    (hz : z ∈ positiveUpper G) (ho : IsOpen (positiveUpper G)) :
    ∃ᶠ r in 𝓝[>] 0, max (G z) 0 ≤ ⨍ w in ball z r, max (G w) 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho z hz
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), max (G z) 0 ≤ ⨍ w in ball z r, max (G w) 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hclosed : closedBall z r ⊆ positiveUpper G := by
      intro w hw
      apply hball
      exact lt_of_le_of_lt hw hr.2
    have heq : (⨍ w in ball z r, max (G w) 0) = ⨍ w in ball z r, G w := by
      apply setAverage_congr_fun measurableSet_ball
      exact Filter.Eventually.of_forall fun w hw => max_eq_left (hball (lt_trans hw hr.2)).2.le
    rw [heq, (hh.mono hclosed).setAverage_ball_eq (μ := volume) hr.1, max_eq_left hz.2.le]
  exact hev.frequently

theorem reachable_unbounded {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im})
    (hh : HarmonicOnNhd G (positiveUpper G))
    (hb : ∀ x : ℝ, G (x : ℂ) ≤ 0) {p : ℂ} (hp : p ∈ positiveUpper G) :
    ¬ Bornology.IsBounded {z | LipJoined (positiveUpper G) p z} := by
  intro hbounded
  let R : Set ℂ := {z | LipJoined (positiveUpper G) p z}
  let K : Set ℂ := closure R
  have ho := positiveUpper_open hc
  have hRopen : IsOpen R := reachable_open ho p
  have hKcompact : IsCompact K := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbounded.closure⟩
  have hKu : K ⊆ {z | 0 ≤ z.im} := closure_upper
  have hcont : ContinuousOn (fun z => max (G z) 0) K := (hc.mono hKu).sup continuousOn_const
  have hsub : ∀ z ∈ interior K, ∃ᶠ r in 𝓝[>] 0, max (G z) 0 ≤ ⨍ w in ball z r, max (G w) 0 := by
    intro z hz
    by_cases hg : 0 < G z
    · exact positivePart_submean hh (positive_of_closure hb (interior_subset hz) hg) ho
    · have he : max (G z) 0 = 0 := max_eq_right (le_of_not_gt hg)
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), max (G z) 0 ≤ ⨍ w in ball z r, max (G w) 0 := by
        filter_upwards [] with r
        rw [he]
        exact average_nonneg fun w => le_max_right _ _
      exact hev.frequently
  have hbd : ∀ ⦃z⦄, z ∈ frontier K → max (G z) 0 ≤ 0 := by
    intro z hz
    have hzK : z ∈ K := hKcompact.isClosed.frontier_subset hz
    by_cases hg : 0 < G z
    · have hzR : z ∈ R := reachable_closure_inter ho p hzK (positive_of_closure hb hzK hg)
      have hzint : z ∈ interior K := (interior_mono subset_closure) (hRopen.interior_eq.symm ▸ hzR)
      exact False.elim ((mem_frontier_iff_notMem_interior hzK).mp hz hzint)
    · simp [max_eq_right (le_of_not_gt hg)]
  have hpK : p ∈ K := subset_closure (LipJoined.refl hp)
  have hmax := hKcompact.le_of_le_setAverage_ball_le_frontier (μ := volume) hcont hsub hbd hpK
  exact (not_le_of_gt hp.2) ((le_max_left (G p) 0).trans hmax)

end CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
