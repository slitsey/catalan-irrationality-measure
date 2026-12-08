module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Configuration
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class
open ClassDPhysicalPaths
open scoped BigOperators

theorem source_integrable_branches {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (F : ArcLabel D → ℂ)
    (hu : Integrable (fun t : ℝ => F (Sum.inl (Sum.inl t))) (volume.restrict (Ioi 0)))
    (hl : Integrable (fun t : ℝ => F (Sum.inl (Sum.inr t))) (volume.restrict (Ioi 0))) :
    Integrable F (groupedSourceMeasure D P r) :=
  FiniteSource.integrable_branches (groupedResidueLabels D r P.crossing) F hu hl

theorem source_integral_branches {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (F : ArcLabel D → ℂ) (hF : Integrable F (groupedSourceMeasure D P r)) :
    (∫ q, F q ∂groupedSourceMeasure D P r) =
      (∫ t in Ioi (0 : ℝ), F (Sum.inl (Sum.inl t))) +
      (∫ t in Ioi (0 : ℝ), F (Sum.inl (Sum.inr t))) +
      ∑ q ∈ groupedResidueLabels D r P.crossing, F (Sum.inr q) :=
  FiniteSource.integral_branches (groupedResidueLabels D r P.crossing) F hF

end CatalanCore.Uniform.Decay.Machine.Lowner
