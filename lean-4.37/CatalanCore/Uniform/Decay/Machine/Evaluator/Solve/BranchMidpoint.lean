module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start
public import Mathlib.Topology.Instances.Rat

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Set Filter Metric
open scoped Topology

/-- A rational box of any prescribed width can contain a real point in its interior. -/
theorem rational_box_neighborhood {n : ℕ} (x : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lo hi : Fin n → ℚ, InBox lo hi x ∧
      (∀ i, (hi i : ℝ)-lo i < δ) ∧ ∀ᶠ u in 𝓝 x, InBox lo hi u := by
  classical
  have hex : ∀ i : Fin n, ∃ a b : ℚ, (a : ℝ) < x i ∧ x i < (b : ℝ) ∧ (b : ℝ)-a < δ := by
    intro i
    obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show x i-δ/2 < x i by linarith)
    obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (show x i < x i+δ/2 by linarith)
    exact ⟨a, b, hax, hxb, by linarith⟩
  choose lo hi hlo hhi hw using hex
  refine ⟨lo, hi, fun i => ⟨(hlo i).le, (hhi i).le⟩, hw, ?_⟩
  have hnear : ∀ i : Fin n, ∀ᶠ u in 𝓝 x, (lo i : ℝ) < u i ∧ u i < (hi i : ℝ) := by
    intro i
    exact ((continuous_apply i).continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hlo i, hhi i⟩))
  filter_upwards [Filter.eventually_all.mpr hnear] with u hu
  exact fun i => ⟨(hu i).1.le, (hu i).2.le⟩

/-- The nearest-root marking is continuous in all parameters at t=1/2. This follows from
the already proved uniform start certificates; no regularity of the chosen family is assumed. -/
theorem branch_midpoint_continuousAt {n : ℕ} (A : CurveIntegral n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ)
    (hy : ∀ᶠ u in 𝓝 x, A.IsBranch u (Y u)) :
    ContinuousAt (fun u => Y u (1/2)) x := by
  have hy0 : A.IsBranch x (Y x) := hy.self_of_nhds
  obtain ⟨ρ0, hρ0, hstart⟩ := Search.start_accurate hy0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ρ, hρ, hρsmall⟩ := exists_rat_btwn (lt_min hρ0 (show (0 : ℝ) < ε/3 by positivity))
  have hρq : (0 : ℚ) < ρ := Rat.cast_pos.mp hρ
  obtain ⟨M, δ, hδ, hs⟩ := hstart ρ hρq (le_of_lt ((lt_min_iff.mp hρsmall).1))
  obtain ⟨lo, hi, hbox, hwidth, hnear⟩ := rational_box_neighborhood x hδ
  let p : Params := ⟨0, 0, ρ, 0, M, 0, 0⟩
  have hsucc := hs p rfl rfl lo hi (fun i => ⟨(hbox i).1, (hbox i).2, hwidth i⟩)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsucc
  have hsound := Search.start_sound hc
  have h0 := hsound x hbox (Y x) hy0
  filter_upwards [hy, hnear] with u hyu hbu
  have hu := hsound u hbu (Y u) hyu
  have hh : dist (Y u (1/2)) (Y x (1/2)) ≤ 2*(ρ : ℝ) := by
    calc
      _ ≤ dist (Y u (1/2)) (toC c) + dist (toC c) (Y x (1/2)) := dist_triangle _ _ _
      _ ≤ (ρ : ℝ)+(ρ : ℝ) := add_le_add (by simpa only [dist_eq_norm] using hu)
        (by simpa only [dist_eq_norm, norm_sub_rev] using h0)
      _ = _ := by ring
  exact hh.trans_lt (by linarith [(lt_min_iff.mp hρsmall).2])

#print axioms branch_midpoint_continuousAt

end CatalanCore.Uniform.Decay.Machine.SolveAux
