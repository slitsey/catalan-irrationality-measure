module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourceArc
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class ClassDPhysicalPaths
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

theorem source_aemeasurable {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) {Y : Type*} [MeasurableSpace Y] (F : ArcLabel D → Y)
    (hu : AEMeasurable (fun t => F (Sum.inl (Sum.inl t))) (volume.restrict (Ioi 0)))
    (hl : AEMeasurable (fun t => F (Sum.inl (Sum.inr t))) (volume.restrict (Ioi 0))) :
    AEMeasurable F (groupedSourceMeasure D P r) :=
  FiniteSource.aemeasurable_branches (groupedResidueLabels D r P.crossing) F hu hl

set_option backward.isDefEq.respectTransparency false in
theorem source_config_aemeasurable {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (γ : ℝ → ℂ) (hγ : LocallyLipschitzOn (Ici 0) γ) (x : ℝ)
    {n : ℕ} (hn : 0<n) : AEMeasurable (configSite D γ x n) (groupedSourceMeasure D P r) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ContinuousOn γ (Ioi (0 : ℝ)) := hγ.continuousOn.mono Ioi_subset_Ici_self
  have hcl : ContinuousOn (fun t => star (γ t)) (Ioi (0 : ℝ)) := by
    simpa only [Complex.star_def, Function.comp_def] using Complex.continuous_conj.comp_continuousOn hc
  apply source_aemeasurable P r
  · simpa only [configSite, scaledConfig, configHelper, Sum.elim_inl,
      mul_div_cancel_left₀ _ hnC] using
        (hc.aemeasurable measurableSet_Ioi).prodMk
          (aemeasurable_const : AEMeasurable (fun _ : ℝ => ((0,0) : ℕ×ℕ)) (volume.restrict (Ioi 0)))
  · simpa only [configSite, scaledConfig, configHelper, Sum.elim_inl, Sum.elim_inr,
      mul_div_cancel_left₀ _ hnC] using
        (hcl.aemeasurable measurableSet_Ioi).prodMk
          (aemeasurable_const : AEMeasurable (fun _ : ℝ => ((0,0) : ℕ×ℕ)) (volume.restrict (Ioi 0)))


theorem arcDensity_measurable (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n : ℕ) :
    Measurable (arcDensity D γ n) := by
  unfold arcDensity
  exact (((measurable_deriv (fun s => (n : ℂ)*γ s)).norm.div_const (n : ℝ)).sumElim
    ((measurable_deriv (fun s => (n : ℂ)*star (γ s))).norm.div_const (n : ℝ))).sumElim measurable_const
end CatalanCore.Uniform.Decay.Machine.Lowner




