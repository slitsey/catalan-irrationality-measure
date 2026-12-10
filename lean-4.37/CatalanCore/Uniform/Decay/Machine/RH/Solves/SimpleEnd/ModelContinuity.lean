module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PlacedContinuity

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.model_uniform_parameters {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (D : EndDisc E) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ ball (endpointCentre C k : ℂ) D.radius \ marked C)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) (o : Offset P) (parity : Fin 2) :
    TendstoUniformlyOn (fun p z => physicalModel P k E.f p.1 p.2 o parity z)
      (physicalModel P k E.f κ t o parity) (𝓝[circleParameters] (κ,t)) K ∧
    TendstoUniformlyOn (fun p z => (physicalModel P k E.f p.1 p.2 o parity z)⁻¹)
      (fun z => (physicalModel P k E.f κ t o parity z)⁻¹) (𝓝[circleParameters] (κ,t)) K := by
  have hf : ContinuousOn E.f K :=
    fun z hz => (D.phases z (hKU hz).1).f_analytic.continuousAt.continuousWithinAt
  have hf0 : ∀ z ∈ K, E.f z ≠ 0 := by
    intro z hz
    apply (D.phases z (hKU hz).1).f_nonzero
    intro he
    exact (hKU hz).2 (he.symm ▸ endpointCentre_mem_marked C k)
  obtain ⟨R,hR,hcore⟩ := compact_modelCore_bounds hK hf hf0
  have hs : ∀ z ∈ K, ScalarPoint P k z := fun z hz => D.scalars z (hKU hz).1
  have hside (b : Bool) := compact_placed_core_uniform
    (U := physicalGauge P k o parity (if b then 0 else 1))
    (V := physicalGauge P k o parity (if b then 2 else 3))
    (Q := fun z => modelCore (E.f z))
    (sheetPlacement k) circleParameters_compact hK
    (physicalGauge_continuousOn hs o parity _) (physicalGauge_continuousOn hs o parity _)
    (fun _ hp _ hz => physicalGauge_unit hs o parity _ hp hz)
    (fun _ hp _ hz => physicalGauge_unit hs o parity _ hp hz)
    (fun z hz => modelCore_unit (hf0 z hz)) hR
    (fun z hz => (hcore z hz).1) (fun z hz => (hcore z hz).2) (show (κ,t) ∈ circleParameters from ⟨hκ,ht⟩)
  constructor
  · have hh := uniform_piecewise
      ((hside true).1.mono (show {z ∈ K | 0 ≤ z.im} ⊆ K from fun _ hz => hz.1))
      ((hside false).1.mono (show {z ∈ K | ¬0 ≤ z.im} ⊆ K from fun _ hz => hz.1))
    convert hh using 1
    all_goals first | rfl | (funext p z; dsimp only [physicalModel,modelAt]; split_ifs <;> rfl) | (funext z; dsimp only [physicalModel,modelAt]; split_ifs <;> rfl)
  · have hh := uniform_piecewise
      ((hside true).2.mono (show {z ∈ K | 0 ≤ z.im} ⊆ K from fun _ hz => hz.1))
      ((hside false).2.mono (show {z ∈ K | ¬0 ≤ z.im} ⊆ K from fun _ hz => hz.1))
    have heq (p : ℂ × ℂ) (z : ℂ) :
        (if 0 ≤ z.im then
          (place (sheetPlacement k) (modelCore (E.f z)*physicalGauge P k o parity 0 (p,z))
            (physicalGauge P k o parity 2 (p,z)))⁻¹
        else
          (place (sheetPlacement k) (modelCore (E.f z)*physicalGauge P k o parity 1 (p,z))
            (physicalGauge P k o parity 3 (p,z)))⁻¹) =
        (physicalModel P k E.f p.1 p.2 o parity z)⁻¹ := by
      unfold physicalModel modelAt
      split_ifs <;> rfl
    exact (hh.congr_right (fun z _ => heq (κ,t) z)).congr
      (Eventually.of_forall (fun p z _ => heq p z))

theorem EndDisc.model_continuous {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (D : EndDisc E) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ ball (endpointCentre C k : ℂ) D.radius \ marked C)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℂ × ℂ in 𝓝[circleParameters] (κ,t), ∀ o parity z, z ∈ K → z.im ≠ 0 →
      ‖physicalModel P k E.f p.1 p.2 o parity z-physicalModel P k E.f κ t o parity z‖ ≤ ε ∧
      ‖(physicalModel P k E.f p.1 p.2 o parity z)⁻¹-(physicalModel P k E.f κ t o parity z)⁻¹‖ ≤ ε := by
  have he (v : Offset P × Fin 2) :
      ∀ᶠ p : ℂ × ℂ in 𝓝[circleParameters] (κ,t), ∀ z ∈ K,
        ‖physicalModel P k E.f p.1 p.2 v.1 v.2 z-physicalModel P k E.f κ t v.1 v.2 z‖ ≤ ε ∧
        ‖(physicalModel P k E.f p.1 p.2 v.1 v.2 z)⁻¹-(physicalModel P k E.f κ t v.1 v.2 z)⁻¹‖ ≤ ε := by
    obtain ⟨hu,hi⟩ := D.model_uniform_parameters hK hKU hκ ht v.1 v.2
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε,
      Metric.tendstoUniformlyOn_iff.mp hi ε hε] with p hpU hpI z hz
    exact ⟨by simpa only [dist_eq_norm,norm_sub_rev] using (hpU z hz).le,
      by simpa only [dist_eq_norm,norm_sub_rev] using (hpI z hz).le⟩
  filter_upwards [Filter.eventually_all.mpr he] with p hp
  intro o parity z hz _
  exact hp (o,parity) z hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

