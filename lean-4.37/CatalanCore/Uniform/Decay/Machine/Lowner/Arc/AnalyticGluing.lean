module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.RealGerm
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology Metric

/-- Local holomorphic extensions along a real interval glue on one open
complex neighborhood; their uniqueness follows from the identity theorem. -/
 theorem glue_real_interval_balls (f : ℝ → ℂ)
    (r : Icc (0:ℝ) 1 → ℝ) (g : Icc (0:ℝ) 1 → ℂ → ℂ)
    (hr : ∀ a, 0<r a) (hg : ∀ a, AnalyticOnNhd ℂ (g a) (ball (a.val:ℂ) (r a)))
    (he : ∀ a x, x ∈ Icc (0:ℝ) 1 → (x:ℂ) ∈ ball (a.val:ℂ) (r a) → g a (x:ℂ)=f x) :
    ∃ (G : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
      (∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ U) ∧ AnalyticOnNhd ℂ G U ∧
      (∀ x ∈ Icc (0:ℝ) 1, G (x:ℂ)=f x) := by
  classical
  have hcompat : ∀ a b z, z ∈ ball (a.val:ℂ) (r a) → z ∈ ball (b.val:ℂ) (r b) → g a z=g b z := by
    intro a b z hza hzb
    obtain ⟨x,hx,hxm⟩ := real_ball_overlap a.property b.property (hr a) (hr b) hza hzb
    have hconn : IsPreconnected (ball (a.val:ℂ) (r a) ∩ ball (b.val:ℂ) (r b)) :=
      ((convex_ball (a.val:ℂ) (r a)).inter (convex_ball (b.val:ℂ) (r b))).isPreconnected
    have hopen : IsOpen (ball (a.val:ℂ) (r a) ∩ ball (b.val:ℂ) (r b)) := isOpen_ball.inter isOpen_ball
    have hreal : ∀ᶠ y : ℝ in 𝓝 x, g a (y:ℂ)=g b (y:ℂ) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hopen.mem_nhds hxm),
        isOpen_Ioo.mem_nhds hx] with y hy hyI
      rw [he a y (Ioo_subset_Icc_self hyI) hy.1,he b y (Ioo_subset_Icc_self hyI) hy.2]
    exact analytic_eqOn_of_real_germ ((hg a).mono inter_subset_left)
      ((hg b).mono inter_subset_right) hconn hxm hreal ⟨hza,hzb⟩
  let U : Set ℂ := ⋃ a : Icc (0:ℝ) 1, ball (a.val:ℂ) (r a)
  let G : ℂ → ℂ := fun z => if h : ∃ a : Icc (0:ℝ) 1, z ∈ ball (a.val:ℂ) (r a)
    then g h.choose z else 0
  have hG : ∀ a z, z ∈ ball (a.val:ℂ) (r a) → G z=g a z := by
    intro a z hz
    have h : ∃ b : Icc (0:ℝ) 1, z ∈ ball (b.val:ℂ) (r b) := ⟨a,hz⟩
    dsimp only [G]
    rw [dif_pos h]
    exact hcompat h.choose a z h.choose_spec hz
  refine ⟨G,U,isOpen_iUnion (fun _ => isOpen_ball),?_,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  · intro z hz
    obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    apply ((hg a) z ha).congr
    filter_upwards [isOpen_ball.mem_nhds ha] with w hw
    exact (hG a w hw).symm
  · intro x hx
    rw [hG ⟨x,hx⟩ (x:ℂ) (mem_ball_self (hr ⟨x,hx⟩))]
    exact he ⟨x,hx⟩ x hx (mem_ball_self (hr ⟨x,hx⟩))

#print axioms glue_real_interval_balls
/-- A holomorphic germ at each real parameter, agreeing with one real curve,
extends that curve holomorphically on a single open neighborhood. -/
 theorem glue_real_interval (f : ℝ → ℂ)
    (h : ∀ a ∈ Icc (0:ℝ) 1, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (a:ℂ) ∧
      (fun x => f x) =ᶠ[𝓝[Icc (0:ℝ) 1] a] (fun x => g (x:ℂ))) :
    ∃ (G : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
      (∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ U) ∧ AnalyticOnNhd ℂ G U ∧
      (∀ x ∈ Icc (0:ℝ) 1, G (x:ℂ)=f x) := by
  classical
  have hcharts : ∀ a : Icc (0:ℝ) 1, ∃ (r : ℝ) (g : ℂ → ℂ), 0<r ∧
      AnalyticOnNhd ℂ g (ball (a.val:ℂ) r) ∧
      (∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ ball (a.val:ℂ) r → g (x:ℂ)=f x) := by
    intro a
    obtain ⟨g,hga,heq⟩ := h a.val a.property
    obtain ⟨R,hR,hgR⟩ := hga.exists_ball_analyticOnNhd
    obtain ⟨V,hV,ha,hsub⟩ := mem_nhdsWithin.mp heq
    obtain ⟨δ,hδ,hδsub⟩ := Metric.isOpen_iff.mp hV a.val ha
    refine ⟨min R δ,g,lt_min hR hδ,hgR.mono (ball_subset_ball (min_le_left _ _)),?_⟩
    intro x hx hball
    have hdist : dist x a.val < min R δ := by
      simpa only [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real] using hball
    have hxV : x ∈ V := hδsub (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)))
    exact (hsub ⟨hxV,hx⟩).symm
  choose r g hr hg he using hcharts
  exact glue_real_interval_balls f r g hr hg (fun a x hx hball => he a x hx hball)

#print axioms glue_real_interval
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

