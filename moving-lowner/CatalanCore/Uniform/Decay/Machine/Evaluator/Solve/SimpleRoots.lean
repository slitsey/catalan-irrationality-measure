module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRoot
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Set Filter Metric
open scoped Topology

/-- A simple complex root has a common uniqueness disc for all nearby parameters. -/
theorem simple_root_near_unique {X : Type*} [MetricSpace X]
    (Φ Py : X → ℂ → ℂ) {p : X} {z : ℂ}
    (hc : ContinuousAt (fun u : X × ℂ => Py u.1 u.2) (p,z))
    (hd : ∀ q w, HasDerivAt (Φ q) (Py q w) w) (hn : Py p z ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ q, dist q p < δ → ∀ y w,
      dist y z < δ → dist w z < δ → Φ q y = 0 → Φ q w = 0 → y = w := by
  have ha : 0 < ‖Py p z‖/4 := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  have hnear := hc.tendsto.eventually (Metric.ball_mem_nhds (Py p z) ha)
  obtain ⟨ε, hε, hεbound⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε/2, half_pos hε, ?_⟩
  intro q hq y w hy hw h0 h1
  apply root_unique_of_deriv_close hn (hd q) ?_
    (show y ∈ closedBall z (ε/2) from hy.le) (show w ∈ closedBall z (ε/2) from hw.le) h0 h1
  intro v hv
  have hpv : dist (q,v) (p,z) < ε := by
    rw [Prod.dist_eq]
    exact max_lt (by linarith) (by have hh := mem_closedBall.mp hv; linarith)
  have hh := hεbound hpv
  exact (by simpa only [mem_ball, dist_eq_norm] using hh.le)

/-- Two continuous sections of simple polynomial roots agreeing once agree on a connected path. -/
theorem simple_root_sections_eq {X : Type*} [MetricSpace X] {S : Set X} (hS : IsPreconnected S)
    (Φ Py : X → ℂ → ℂ) (hPy : Continuous (fun u : X × ℂ => Py u.1 u.2))
    (hd : ∀ q w, HasDerivAt (Φ q) (Py q w) w)
    {y z : X → ℂ} (hy : ContinuousOn y S) (hz : ContinuousOn z S)
    (hry : ∀ t ∈ S, Φ t (y t) = 0) (hrz : ∀ t ∈ S, Φ t (z t) = 0)
    (hne : ∀ t ∈ S, Py t (y t) ≠ 0) {t0 : X} (ht0 : t0 ∈ S) (h0 : y t0 = z t0) : EqOn y z S := by
  letI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hY : Continuous (fun t : S => y t.val) := continuousOn_iff_continuous_domRestrict.mp hy
  have hZ : Continuous (fun t : S => z t.val) := continuousOn_iff_continuous_domRestrict.mp hz
  let T : Set S := {t | y t.val = z t.val}
  have hTc : IsClosed T := isClosed_eq hY hZ
  have hTo : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨δ, hδ, huniq⟩ := simple_root_near_unique Φ Py (hPy.continuousAt) hd (hne t.val t.property)
    have hz0 : z t.val = y t.val := ht.symm
    have hp := continuous_subtype_val.continuousAt.eventually (Metric.ball_mem_nhds t.val hδ)
    have hy' := hY.continuousAt.eventually (Metric.ball_mem_nhds (y t.val) hδ)
    have hz' := hZ.continuousAt.eventually (Metric.ball_mem_nhds (z t.val) hδ)
    filter_upwards [hp, hy', hz'] with u hup huy huz
    exact huniq u.val hup (y u.val) (z u.val) huy (by simpa only [hz0] using huz)
      (hry u.val u.property) (hrz u.val u.property)
  have hTu : T = univ := (show IsClopen T from ⟨hTc,hTo⟩).eq_univ ⟨⟨t0,ht0⟩,h0⟩
  intro t ht
  have hh : (⟨t,ht⟩ : S) ∈ T := by rw [hTu]; trivial
  exact hh

#print axioms simple_root_near_unique
#print axioms simple_root_sections_eq

end CatalanCore.Uniform.Decay.Machine.SolveAux

