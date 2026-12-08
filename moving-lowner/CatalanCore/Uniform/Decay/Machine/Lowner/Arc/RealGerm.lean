module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology Metric

 theorem analytic_eqOn_of_real_germ {f g : ℂ → ℂ} {U : Set ℂ} {x : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    (hx : (x:ℂ) ∈ U) (he : ∀ᶠ t : ℝ in 𝓝 x, f (t:ℂ)=g (t:ℂ)) : EqOn f g U := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have he' : ∀ᶠ t : ℝ in 𝓝[≠] x, f (t:ℂ)=g (t:ℂ) := nhdsWithin_le_nhds he
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU hx (ht.frequently he'.frequently)

/-- Overlapping balls centered on the unit interval have an interior real
point in their intersection. -/
 theorem real_ball_overlap {a b r s : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0<r) (hs : 0<s) {z : ℂ} (hza : z ∈ ball (a:ℂ) r) (hzb : z ∈ ball (b:ℂ) s) :
    ∃ x ∈ Ioo (0:ℝ) 1, (x:ℂ) ∈ ball (a:ℂ) r ∩ ball (b:ℂ) s := by
  have hA : |z.re-a|<r := by
    calc
      _ = |(z-(a:ℂ)).re| := by simp
      _ ≤ ‖z-(a:ℂ)‖ := Complex.abs_re_le_norm _
      _ < r := by simpa only [Metric.mem_ball,dist_eq_norm] using hza
  have hB : |z.re-b|<s := by
    calc
      _ = |(z-(b:ℂ)).re| := by simp
      _ ≤ ‖z-(b:ℂ)‖ := Complex.abs_re_le_norm _
      _ < s := by simpa only [Metric.mem_ball,dist_eq_norm] using hzb
  obtain ⟨hAl,hAu⟩ := abs_lt.mp hA
  obtain ⟨hBl,hBu⟩ := abs_lt.mp hB
  let l := max (max (a-r) (b-s)) 0
  let h := min (min (a+r) (b+s)) 1
  have hlh : l<h := by
    dsimp only [l,h]
    simp only [max_lt_iff,lt_min_iff]
    repeat' constructor
    all_goals linarith [ha.1,ha.2,hb.1,hb.2]
  let x := (l+h)/2
  have hxl : l<x := by dsimp only [x]; linarith
  have hxh : x<h := by dsimp only [x]; linarith
  have hx0 : 0<x := lt_of_le_of_lt (le_max_right _ _) hxl
  have hx1 : x<1 := lt_of_lt_of_le hxh (min_le_right _ _)
  have hla : a-r ≤ l := (le_max_left _ _).trans (le_max_left _ _)
  have hlb : b-s ≤ l := (le_max_right _ _).trans (le_max_left _ _)
  have hha : h ≤ a+r := (min_le_left _ _).trans (min_le_left _ _)
  have hhb : h ≤ b+s := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨x,⟨hx0,hx1⟩,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms analytic_eqOn_of_real_germ
#print axioms real_ball_overlap
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
