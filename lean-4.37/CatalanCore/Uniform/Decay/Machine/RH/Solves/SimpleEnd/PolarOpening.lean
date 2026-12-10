module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhaseAngle

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

def polarPoint (p : ℝ × ℝ) : ℂ := (p.1 : ℂ)*(Real.cos p.2+Real.sin p.2*I)

def polarRegion (r a b : ℝ) : Set ℂ := polarPoint '' (Ioo (0 : ℝ) r ×ˢ Icc a b)

theorem polarPoint_continuous : Continuous polarPoint := by unfold polarPoint; fun_prop

theorem polarPoint_norm {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ‖polarPoint p‖ = p.1 := by
  simp [polarPoint,norm_mul,Complex.norm_cos_add_sin_mul_I,Real.norm_of_nonneg hp]

theorem polarPoint_arg {p : ℝ × ℝ} (hp : 0 < p.1) (hθ : p.2 ∈ Ioc (-Real.pi) Real.pi) :
    (polarPoint p).arg = p.2 := by
  simpa [polarPoint,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_mul_cos_add_sin_mul_I hp hθ

theorem polarRegion_preconnected (r a b : ℝ) : IsPreconnected (polarRegion r a b) :=
  (isPreconnected_Ioo.prod isPreconnected_Icc).image polarPoint polarPoint_continuous.continuousOn

theorem mem_polarRegion {z : ℂ} {r a b : ℝ} (hz : z ≠ 0) (hr : ‖z‖ < r)
    (ha : a ≤ z.arg) (hb : z.arg ≤ b) : z ∈ polarRegion r a b := by
  exact ⟨(‖z‖,z.arg),⟨⟨norm_pos_iff.mpr hz,hr⟩,ha,hb⟩,by
    simpa [polarPoint,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.norm_mul_cos_add_sin_mul_I z⟩

theorem polarRegion_subset_ball (r a b : ℝ) : polarRegion r a b ⊆ ball (0 : ℂ) r := by
  rintro z ⟨p,hp,rfl⟩
  simpa only [mem_ball,dist_zero_right,polarPoint_norm hp.1.1.le] using hp.1.2

theorem preconnected_subset_of_frontier_disjoint {α : Type*} [TopologicalSpace α] {S U : Set α}
    (hS : IsPreconnected S) (hU : IsOpen U) (hhit : (S ∩ U).Nonempty)
    (havoid : Disjoint S (frontier U)) : S ⊆ U := by
  apply hS.subset_of_closure_inter_subset hU hhit
  intro z hz
  by_contra hnot
  have hf : z ∈ frontier U := by
    rw [frontier,hU.interior_eq]
    exact ⟨hz.1,hnot⟩
  exact disjoint_left.mp havoid hz.2 hf

theorem polar_image_subset_open {g : ℂ → ℂ} {r a b : ℝ} {U : Set ℂ}
    (hg : ContinuousOn g (ball (0 : ℂ) r)) (hU : IsOpen U)
    (hhit : (g '' polarRegion r a b ∩ U).Nonempty)
    (havoid : ∀ w ∈ polarRegion r a b, g w ∉ frontier U) :
    g '' polarRegion r a b ⊆ U := by
  apply preconnected_subset_of_frontier_disjoint
    ((polarRegion_preconnected r a b).image g (hg.mono (polarRegion_subset_ball r a b))) hU hhit
  apply disjoint_left.mpr
  rintro z ⟨w,hw,rfl⟩ hz
  exact havoid w hw hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

