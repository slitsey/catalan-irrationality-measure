module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Geometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.TipJet
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} {F : FiniteEnd A} {b : Bool}
namespace AnalyticLift
variable (L : F.AnalyticLift b)

 theorem tip_deriv_ne_zero (hW : AnalyticAt ℂ W I) (hord : analyticOrderAt W I=3) :
    deriv L.map 0 ≠ 0 := by
  obtain ⟨g,hga,hg0,hgd,heq⟩ := F.tip_chart b hW hord
  have he : ∀ᶠ σ : ℝ in 𝓝[>] 0, L.map (σ:ℂ)=g (σ:ℂ) := by
    have hh := eventually_nhdsWithin_iff.mp heq
    have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<1 := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hs,self_mem_nhdsWithin] with σ hσ hσ1 hσ0
    rw [L.real_eq σ ⟨hσ0.le,hσ1.le⟩]
    exact hσ ⟨hσ0.le,hσ1.le⟩
  have hLa : AnalyticAt ℂ L.map 0 := by simpa only [Complex.ofReal_zero] using L.analytic _ (L.contains 0 (by norm_num))
  have hgerm := Arc.analytic_eq_of_real_right (x := 0)
    (by simpa only [Complex.ofReal_zero] using hLa) (by simpa only [Complex.ofReal_zero] using hga) he
  simp only [Complex.ofReal_zero] at hgerm
  rw [hgerm.deriv_eq]
  exact hgd

 theorem end_coordinate (d : Data) (h : d.Admissible) {V : ℂ → ℂ}
    (hV : AnalyticAt ℂ V 0) (hV0 : V 0=(F.bound:ℂ)*I)
    (hVe : V =ᶠ[𝓝[Band.quarter] (0:ℂ)] (fun u => W (Band.quarterLift d F.point u)))
    (hord : analyticOrderAt (fun u => V u-V 0) 0=endOrder b) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0=0 ∧ deriv u 0 ≠ 0 ∧
      (fun ζ => projection d.ξ d.η (L.map (1-ζ))) =ᶠ[𝓝 (0:ℂ)]
        (fun ζ => (d.realProjection F.point:ℂ)+(u ζ)^2) := by
  obtain ⟨u,hua,hu0,hud,heq⟩ := F.end_chart d h b hV hV0 hVe hord
  have he : ∀ᶠ σ : ℝ in 𝓝[<] 1, L.map (σ:ℂ)=endMap d F.point u (σ:ℂ) := by
    have hh := eventually_nhdsWithin_iff.mp heq
    have hs : ∀ᶠ σ : ℝ in 𝓝[<] 1, 0<σ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hs,self_mem_nhdsWithin] with σ hσ hσ0 hσ1
    rw [L.real_eq σ ⟨hσ0.le,hσ1.le⟩]
    exact hσ ⟨hσ0.le,hσ1.le⟩
  have hLa : AnalyticAt ℂ L.map 1 := by simpa only [Complex.ofReal_one] using L.analytic _ (L.contains 1 (by norm_num))
  have hgerm := Arc.analytic_eq_of_real_left (x := 1)
    (by simpa only [Complex.ofReal_one] using hLa)
    (by simpa only [Complex.ofReal_one] using endMap_analytic d h F.point hua hu0) he
  simp only [Complex.ofReal_one] at hgerm
  have ht : Tendsto (fun ζ : ℂ => 1-ζ) (𝓝 (0:ℂ)) (𝓝 (1:ℂ)) := by
    have hc : ContinuousAt (fun ζ : ℂ => 1-ζ) 0 := by fun_prop
    simpa only [sub_zero] using hc.tendsto
  refine ⟨u,hua,hu0,hud,?_⟩
  filter_upwards [ht.eventually hgerm] with ζ hζ
  rw [hζ,endMap,show (1:ℂ)-(1-ζ)=ζ from by ring]
  have hh := Band.quarterLift_projection d h F.point_ne_zero (u ζ)
  rw [Data.z_ofReal] at hh
  simpa only [Data.z] using hh
end AnalyticLift
end FiniteEnd
#print axioms FiniteEnd.AnalyticLift.tip_deriv_ne_zero
#print axioms FiniteEnd.AnalyticLift.end_coordinate
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

