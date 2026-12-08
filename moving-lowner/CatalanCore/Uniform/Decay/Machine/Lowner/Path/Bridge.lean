module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set Filter Topology Metric
open EscapeAux

def upperLevel (G : ℂ → ℝ) (δ : ℝ) : Set ℂ := {z | 0 < z.im ∧ -δ < G z}

theorem upperLevel_open {G : ℂ → ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im}) (δ : ℝ) :
    IsOpen (upperLevel G δ) := by
  have h := positiveUpper_open (hc.add (g := fun _ => δ) continuousOn_const)
  change IsOpen (positiveUpper (fun z => G z + δ)) at h
  have he : positiveUpper (fun z => G z + δ) = upperLevel G δ := by
    ext z
    change (0 < z.im ∧ 0 < G z + δ) ↔ (0 < z.im ∧ -δ < G z)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rwa [he] at h

theorem upper_ball {G : ℂ → ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im})
    {δ : ℝ} (hδ : 0 < δ) {j : ℂ} (hj : 0 ≤ j.im) (hG : 0 ≤ G j) :
    ∃ r > 0, ∀ z : ℂ, dist z j < r → 0 < z.im → z ∈ upperLevel G δ := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc j hj) δ hδ
  refine ⟨r, hr, fun z hz hi => ⟨hi, ?_⟩⟩
  have h := hball hi.le hz
  rw [Real.dist_eq] at h
  have := (abs_lt.mp h).1
  linarith

theorem upperBall_convex (j : ℂ) (r : ℝ) : Convex ℝ (ball j r ∩ {z : ℂ | 0 < z.im}) :=
  (convex_ball j r).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)

theorem join_in_upperBall {G : ℂ → ℝ} {δ r : ℝ} {j a b : ℂ}
    (hball : ∀ z : ℂ, dist z j < r → 0 < z.im → z ∈ upperLevel G δ)
    (ha : dist a j < r ∧ 0 < a.im) (hb : dist b j < r ∧ 0 < b.im) :
    LipJoined (upperLevel G δ) a b := by
  apply (convex_lipJoined (upperBall_convex j r) ha hb).mono
  intro z hz
  exact hball z hz.1 hz.2

/-- A connected free arc lies in the same Lipschitz reachability class as any
nearby vertical start. Only connectedness, rather than rectifiability, is needed. -/
theorem bridge_to_positive {G : ℂ → ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im})
    {δ : ℝ} (hδ : 0 < δ) {j : ℂ} {S : Set ℂ}
    (hS : IsPreconnected S) (hSU : S ⊆ upperLevel G δ)
    (hj : j ∈ closure S) (hjG : 0 ≤ G j) (hji : 0 ≤ j.im)
    {q : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ z : ℂ, dist z j < r → 0 < z.im → z ∈ upperLevel G δ)
    (hq : dist q j < r ∧ 0 < q.im)
    (hmeet : ∃ k ∈ closure S, k ∈ closure (PositiveUpper G))
    (hclosedG : ∀ k ∈ closure S, 0 ≤ k.im ∧ 0 ≤ G k) :
    ∃ p ∈ PositiveUpper G, LipJoined (upperLevel G δ) q p := by
  let R : Set ℂ := {z | LipJoined (upperLevel G δ) q z}
  have ho := upperLevel_open hc δ
  have hRo : IsOpen R := reachable_open ho q
  obtain ⟨s, hs, hsj⟩ := Metric.mem_closure_iff.mp hj r hr
  have hsR : s ∈ R := join_in_upperBall hball hq ⟨by simpa only [dist_comm] using hsj, (hSU hs).1⟩
  have hSR : S ⊆ R := hS.subset_of_closure_inter_subset hRo ⟨s, hs, hsR⟩ (by
    intro z hz
    exact reachable_closure_inter ho q hz.1 (hSU hz.2))
  have hclosure : closure S ⊆ closure R := closure_mono hSR
  obtain ⟨k, hkS, hkP⟩ := hmeet
  obtain ⟨ε, hε, hεball⟩ := upper_ball hc hδ (hclosedG k hkS).1 (hclosedG k hkS).2
  obtain ⟨a, haR, hak⟩ := Metric.mem_closure_iff.mp (hclosure hkS) ε hε
  obtain ⟨p, hpP, hpk⟩ := Metric.mem_closure_iff.mp hkP ε hε
  refine ⟨p, hpP, haR.trans ?_⟩
  exact join_in_upperBall hεball ⟨by simpa only [dist_comm] using hak, haR.target.1⟩
    ⟨by simpa only [dist_comm] using hpk, hpP.1⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
