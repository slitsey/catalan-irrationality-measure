module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.QuarterClosure

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric CoverAux

def unchargedClosed (d : Data) : Set ℂ := {z | 0 ≤ z.im ∧ z ≠ 0 ∧
  CoverAux.eval d.P (d.z z) ≠ 0 ∧ d.z z ≠ 1 ∧ d.z z ≠ (d.e : ℂ)}

theorem continued_phase_continuous (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w) :
    ContinuousOn (continuedPotential Θ) (unchargedClosed d) := by
  apply continuousOn_extendFrom
  · intro z hz
    change z ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.1
  · intro z hz
    by_cases hp : 0 < z.im
    · exact ⟨Θ z,(hΘ z hp)⟩
    · have hi : z.im = 0 := le_antisymm (le_of_not_gt hp) hz.1
      have heq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
      have hj : z.re ≠ 0 := by
        intro hr
        apply hz.2.1
        rw [← heq,hr,Complex.ofReal_zero]
      obtain ⟨θ,hθ,heθ,hθexp⟩ := continuous_phase_extension d h hΘ hexp hj
        (by simpa only [← Data.z_ofReal,heq] using hz.2.2.1)
        (by intro hh; apply hz.2.2.2.1; rw [← heq,Data.z_ofReal,hh,Complex.ofReal_one])
        (by intro hh; apply hz.2.2.2.2; rw [← heq,Data.z_ofReal,hh])
      refine ⟨θ z,?_⟩
      have hh := (hθ.tendsto.mono_left (nhdsWithin_le_nhds (s := upper))).congr' heθ
      simpa only [heq] using hh

theorem quarterLift_unchargedClosed (d : Data) (h : d.Admissible) {j : ℝ} (hj : j ≠ 0)
    (hp : CoverAux.eval d.P (d.realProjection j : ℂ) ≠ 0)
    (h1 : d.realProjection j ≠ 1) (he : d.realProjection j ≠ d.e) :
    ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ closure quarter → quarterLift d j u ∈ unchargedClosed d := by
  have hz : ContinuousAt (fun u : ℂ => d.z (quarterLift d j u)) 0 := by
    have heq : (fun u => d.z (quarterLift d j u)) = (fun u : ℂ => d.z j+u^2) :=
      funext (quarterLift_projection d h hj)
    rw [heq]
    fun_prop
  have hz0 : d.z (quarterLift d j 0) = (d.realProjection j : ℂ) := by
    rw [quarterLift_zero d h j,Data.z_ofReal]
  have hpc : ContinuousAt (fun u => CoverAux.eval d.P (d.z (quarterLift d j u))) 0 :=
    (Polynomial.continuous (d.P.map (algebraMap ℝ ℂ))).continuousAt.comp hz
  have hp0 : CoverAux.eval d.P (d.z (quarterLift d j 0)) ≠ 0 := by rwa [hz0]
  have h10 : d.z (quarterLift d j 0) ≠ 1 := by rw [hz0]; exact_mod_cast h1
  have he0 : d.z (quarterLift d j 0) ≠ (d.e : ℂ) := by rw [hz0]; exact_mod_cast he
  filter_upwards [quarterLift_closed_upper d h hj,hpc.eventually_ne hp0,
    hz.eventually_ne h10,hz.eventually_ne he0] with u hu hpu h1u heu huq
  exact ⟨(hu huq).1,(hu huq).2,hpu,h1u,heu⟩

theorem quarter_continuous_boundary_germ (d : Data) (h : d.Admissible) (j : ℝ)
    {F V : ℂ → ℂ} {S : Set ℂ} (hc : ContinuousOn F S)
    (hmap : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ closure quarter → quarterLift d j u ∈ S)
    (hV : AnalyticAt ℂ V 0)
    (he : V =ᶠ[𝓝[quarter] (0 : ℂ)] (fun u => F (quarterLift d j u))) :
    ∃ r > 0, EqOn V (fun u => F (quarterLift d j u)) (ball (0 : ℂ) r ∩ closure quarter) := by
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp
    (hV.eventually_analyticAt.and ((quarterLift_analytic d h j).eventually_analyticAt.and hmap))
  have hVc : ContinuousOn V (ball (0 : ℂ) R ∩ closure quarter) :=
    fun u hu => (hball (mem_ball.mp hu.1)).1.continuousAt.continuousWithinAt
  have hLc : ContinuousOn (quarterLift d j) (ball (0 : ℂ) R ∩ closure quarter) :=
    fun u hu => (hball (mem_ball.mp hu.1)).2.1.continuousAt.continuousWithinAt
  exact quarter_closure_eq hR hVc (hc.comp hLc (fun u hu => (hball (mem_ball.mp hu.1)).2.2 hu.2)) he

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
