module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Escape.Maximum
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

open Set Filter Topology Metric InnerProductSpace
open scoped NNReal

theorem high_convex (H : ℝ) : Convex ℝ {z : ℂ | H ≤ z.im} :=
  (convex_Ici H).linear_preimage Complex.imLm

theorem vertical_lipJoined {G : ℂ → ℝ} {R H : ℝ}
    (hm : ∀ x : ℝ, R ≤ |x| → MonotoneOn (fun y : ℝ => G ⟨x, y⟩) (Ioi 0))
    {z : ℂ} (hz : z ∈ positiveUpper G) (hx : R ≤ |z.re|) (hy : z.im ≤ H) :
    LipJoined (positiveUpper G) z ⟨z.re, H⟩ := by
  let V : Set ℂ := {w | w.re = z.re ∧ z.im ≤ w.im}
  have hV : Convex ℝ V :=
    ((convex_singleton z.re).linear_preimage Complex.reLm).inter ((convex_Ici z.im).linear_preimage Complex.imLm)
  have hVU : V ⊆ positiveUpper G := by
    intro w hw
    have hi : 0 < w.im := hz.1.trans_le hw.2
    refine ⟨hi, hz.2.trans_le ?_⟩
    have h := hm z.re hx hz.1 hi hw.2
    have hze : (⟨z.re, z.im⟩ : ℂ) = z := by apply Complex.ext <;> rfl
    have hwe : (⟨z.re, w.im⟩ : ℂ) = w := by apply Complex.ext; exact hw.1.symm; rfl
    simpa only [hze, hwe] using h
  exact (convex_lipJoined hV (x := z) (y := ⟨z.re, H⟩) ⟨rfl, le_rfl⟩ ⟨rfl, hy⟩).mono hVU

theorem all_join_high {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im})
    (hh : HarmonicOnNhd G (positiveUpper G))
    (hb : ∀ x : ℝ, G (x : ℂ) ≤ 0)
    {R H : ℝ} (hH : 0 < H)
    (hhigh : {z : ℂ | H ≤ z.im} ⊆ positiveUpper G)
    (hm : ∀ x : ℝ, R ≤ |x| → MonotoneOn (fun y : ℝ => G ⟨x, y⟩) (Ioi 0))
    {p : ℂ} (hp : p ∈ positiveUpper G) : LipJoined (positiveUpper G) p ⟨0, H⟩ := by
  have hun := reachable_unbounded hc hh hb hp
  have hex : ∃ z, LipJoined (positiveUpper G) p z ∧ R + H < ‖z‖ := by
    by_contra hn
    apply hun
    apply (isBounded_iff_forall_norm_le).mpr
    refine ⟨R + H, ?_⟩
    intro z hz
    exact le_of_not_gt (fun hg => hn ⟨z, hz, hg⟩)
  obtain ⟨z, hz, hn⟩ := hex
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hz.target.1] at hnorm
  by_cases hy : H ≤ z.im
  · exact hz.trans ((convex_lipJoined (high_convex H) (x := z) (y := ⟨0, H⟩) hy (by change H ≤ H; rfl)).mono hhigh)
  · have hx : R ≤ |z.re| := by linarith
    have hver := vertical_lipJoined hm hz.target hx (le_of_not_ge hy)
    exact (hz.trans hver).trans ((convex_lipJoined (high_convex H) (x := ⟨z.re, H⟩) (y := ⟨0, H⟩) (by change H ≤ H; rfl) (by change H ≤ H; rfl)).mono hhigh)

theorem positiveUpper_pathConnected {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im})
    (hh : HarmonicOnNhd G (positiveUpper G))
    (hb : ∀ x : ℝ, G (x : ℂ) ≤ 0)
    {R H : ℝ} (hH : 0 < H)
    (hhigh : {z : ℂ | H ≤ z.im} ⊆ positiveUpper G)
    (hm : ∀ x : ℝ, R ≤ |x| → MonotoneOn (fun y : ℝ => G ⟨x, y⟩) (Ioi 0)) :
    IsPathConnected (positiveUpper G) := by
  refine ⟨⟨0, H⟩, hhigh (by change H ≤ H; rfl), ?_⟩
  intro p hp
  exact (all_join_high hc hh hb hH hhigh hm hp).symm.joinedIn

end CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
