module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.RootFamily

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Set Filter Metric
open scoped Topology

/-- The nearest-root marking stays continuous after any continuous parameter map. -/
theorem branch_midpoint_continuousAt_map {X : Type*} [TopologicalSpace X] {k : ℕ}
    (A : CurveIntegral k) (g : X → (Fin k → ℝ)) (Y : X → ℝ → ℂ) (x : X)
    (hg : ContinuousAt g x) (hy : ∀ᶠ u in 𝓝 x, A.IsBranch (g u) (Y u)) :
    ContinuousAt (fun u => Y u (1/2)) x := by
  have hy0 : A.IsBranch (g x) (Y x) := hy.self_of_nhds
  obtain ⟨ρ0,hρ0,hstart⟩ := Search.start_accurate hy0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ρ,hρ,hρsmall⟩ := exists_rat_btwn (lt_min hρ0 (show (0 : ℝ)<ε/3 by positivity))
  have hρq : (0 : ℚ)<ρ := Rat.cast_pos.mp hρ
  obtain ⟨M,δ,hδ,hs⟩ := hstart ρ hρq (le_of_lt ((lt_min_iff.mp hρsmall).1))
  obtain ⟨lo,hi,hbox,hwidth,hnear⟩ := rational_box_neighborhood (g x) hδ
  let p : Params := ⟨0,0,ρ,0,M,0,0⟩
  have hsucc := hs p rfl rfl lo hi (fun i => ⟨(hbox i).1,(hbox i).2,hwidth i⟩)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp hsucc
  have hsound := Search.start_sound hc
  have h0 := hsound (g x) hbox (Y x) hy0
  filter_upwards [hy,hg.eventually hnear] with u hyu hbu
  have hu := hsound (g u) hbu (Y u) hyu
  have hh : dist (Y u (1/2)) (Y x (1/2))≤2*(ρ : ℝ) := by
    calc
      _ ≤ dist (Y u (1/2)) (toC c)+dist (toC c) (Y x (1/2)) := dist_triangle _ _ _
      _ ≤ (ρ : ℝ)+(ρ : ℝ) := add_le_add (by simpa only [dist_eq_norm] using hu)
        (by simpa only [dist_eq_norm,norm_sub_rev] using h0)
      _ = _ := by ring
  exact hh.trans_lt (by linarith [(lt_min_iff.mp hρsmall).2])

/-- Joint branch smoothness only along the actual root-unknown map. No derivative
or validity in transverse coefficient directions is required. -/
theorem branch_family_contDiffAt_map {n k : ℕ} (A : CurveIntegral k)
    (g : (Fin n → ℝ) → (Fin k → ℝ)) (hg : ContDiff ℝ 1 g)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1)
    (hy : ∀ᶠ u in 𝓝 x, A.IsBranch (g u) (Y u)) :
    ContDiffAt ℝ 1 (fun p : (Fin n → ℝ) × ℝ => Y p.1 p.2) (x,t) := by
  let lift := fun u : ((Fin n → ℝ) × ℝ) × ℂ => ((g u.1.1,u.1.2),u.2)
  have hl : ContDiff ℝ 1 lift :=
    ((hg.comp (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  apply regular_root_family_contDiffAt
    (fun q => polyVal A.P (g q.1.1) q.1.2 q.2)
    (fun q => polyVal (derivY A.P) (g q.1.1) q.1.2 q.2)
    ((PolynomialCode.contDiff_polyVal A.P).comp hl)
    (((PolynomialCode.contDiff_polyVal (derivY A.P)).comp hl).continuous)
    (fun q => hasDerivAt_polyVal A.P (g q.1.1) q.1.2 q.2) Y x ht
    (branch_midpoint_continuousAt_map A g Y x hg.continuous.continuousAt hy)
  filter_upwards [hy] with u hu
  refine ⟨hu.1,fun s hs => ⟨(hu.2.1 s hs).1,?_⟩⟩
  rw [← (hasDerivAt_polyVal A.P (g u) s (Y u s)).deriv]
  exact (hu.2.1 s hs).2.1

#print axioms branch_family_contDiffAt_map

end CatalanCore.Uniform.Decay.Machine.SolveAux
