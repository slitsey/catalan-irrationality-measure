module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.IntervalRegular

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_local_root_germs {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) :
    ∃ f : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (f i) (x : ℂ)) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), ∀ i, d.G (f i z) z = 0) ∧
      ∀ᶠ z in 𝓝[≠] (x : ℂ), Function.Injective (fun i => f i z) := by
  by_cases he : x = d.ca
  · subst x
    obtain ⟨f,hfa,_,_,hfr,hfi⟩ := real_node_local_enumeration h
    exact ⟨f,hfa,hfr,hfi⟩
  · obtain ⟨_,_,_,_,_,_,h1,hm⟩ := interval_away_ends e I hx
    obtain ⟨U,hU,hxU,f,hfa,hf⟩ := local_enumeration_of_separable h
      (by exact_mod_cast hx0) (by exact_mod_cast h1) (by exact_mod_cast hm)
      (real_interval_separable h I hx hx0 he)
    refine ⟨f,fun i => hfa i x hxU,?_,?_⟩
    · filter_upwards [hU.mem_nhds hxU] with z hz
      intro i
      exact ((hf z hz).2 (f i z)).mpr ⟨i,rfl⟩
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [hU.mem_nhds hxU] with z hz
      exact (hf z hz).1

theorem real_local_upper_enumeration {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ f : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (f i) (ball (x : ℂ) R)) ∧
      (∀ i z, z ∈ ball (x : ℂ) R → d.G (f i z) z = 0) ∧
      ∀ z ∈ ball (x : ℂ) R, 0 < z.im → ∀ y : ℂ, d.G y z = 0 ↔ ∃ i, f i z = y := by
  obtain ⟨f,hfa,hfr,hfi⟩ := real_local_root_germs h I hx hx0
  obtain ⟨_,_,_,_,_,_,h1,hm⟩ := interval_away_ends e I hx
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  have hzm : (x : ℂ) ≠ -1 := by exact_mod_cast hm
  have hA : ∀ᶠ z in 𝓝 (x : ℂ), ∀ i, AnalyticAt ℂ (f i) z :=
    eventually_all.mpr (fun i => (hfa i).eventually_analyticAt)
  have hI : ∀ᶠ z in 𝓝 (x : ℂ), z ≠ (x : ℂ) → Function.Injective (fun i => f i z) := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hfi
  have hD : ∀ᶠ z in 𝓝 (x : ℂ), (d.GPolynomial z).natDegree = 4 := by
    filter_upwards [eventually_ne_nhds hz0,eventually_ne_nhds hz1,eventually_ne_nhds hzm] with z hz0 hz1 hzm
    exact h.degree z hz0 hz1 hzm
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hA.and (hfr.and (hI.and hD)))
  refine ⟨R,hR,f,?_,?_,?_⟩
  · intro i z hz
    exact (hball z hz).1 i
  · intro i z hz
    exact (hball z hz).2.1 i
  · intro z hz hzim
    exact quartic_roots_exhaust d z (fun i => f i z) (hball z hz).2.2.2
      ((hball z hz).2.2.1 (upper_ne_real hzim x)) ((hball z hz).2.1)

#print axioms real_local_root_germs
#print axioms real_local_upper_enumeration

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
