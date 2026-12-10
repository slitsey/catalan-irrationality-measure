module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set
open scoped ENNReal BigOperators

abbrev FiniteSourceLabel (τ : Type*) := (ℝ ⊕ ℝ) ⊕ τ

namespace FiniteSource
variable {τ : Type*} [MeasurableSpace τ]

theorem upper_embedding : MeasurableEmbedding (fun t : ℝ => (Sum.inl (Sum.inl t) : FiniteSourceLabel τ)) :=
  by
    refine ⟨Sum.inl_injective.comp Sum.inl_injective,measurable_inl.comp measurable_inl,?_⟩
    intro s hs
    rw [show (fun t : ℝ => (Sum.inl (Sum.inl t) : FiniteSourceLabel τ))=Sum.inl ∘ Sum.inl from rfl,
      Set.image_comp]
    exact hs.inl_image.inl_image

theorem lower_embedding : MeasurableEmbedding (fun t : ℝ => (Sum.inl (Sum.inr t) : FiniteSourceLabel τ)) :=
  by
    refine ⟨Sum.inl_injective.comp Sum.inr_injective,measurable_inl.comp measurable_inr,?_⟩
    intro s hs
    rw [show (fun t : ℝ => (Sum.inl (Sum.inr t) : FiniteSourceLabel τ))=Sum.inl ∘ Sum.inr from rfl,
      Set.image_comp]
    exact hs.inr_image.inl_image

noncomputable def measure (A : Finset τ) : Measure (FiniteSourceLabel τ) :=
  (volume.restrict (Ioi (0 : ℝ))).map (fun t => Sum.inl (Sum.inl t))+
  (volume.restrict (Ioi (0 : ℝ))).map (fun t => Sum.inl (Sum.inr t))+
  ∑ q∈A,Measure.dirac (Sum.inr q)

instance measure_sigmaFinite (A : Finset τ) : SigmaFinite (measure A) := by
  haveI : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).map
      (fun t : ℝ => (Sum.inl (Sum.inl t) : FiniteSourceLabel τ))) := upper_embedding.sigmaFinite_map
  haveI : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).map
      (fun t : ℝ => (Sum.inl (Sum.inr t) : FiniteSourceLabel τ))) := lower_embedding.sigmaFinite_map
  unfold measure
  infer_instance

variable [MeasurableSingletonClass τ]

instance labelMeasurableSingleton : MeasurableSingletonClass (FiniteSourceLabel τ) where
  measurableSet_singleton q := by
    rcases q with (q|q)|q
    · simpa only [Set.image_singleton] using upper_embedding.measurableSet_image' (measurableSet_singleton q)
    · simpa only [Set.image_singleton] using lower_embedding.measurableSet_image' (measurableSet_singleton q)
    · simpa only [Set.image_singleton] using (measurableSet_singleton q).inr_image

theorem integrable_branches (A : Finset τ) (F : FiniteSourceLabel τ → ℂ)
    (hu : Integrable (fun t : ℝ => F (Sum.inl (Sum.inl t))) (volume.restrict (Ioi 0)))
    (hl : Integrable (fun t : ℝ => F (Sum.inl (Sum.inr t))) (volume.restrict (Ioi 0))) :
    Integrable F (measure A) := by
  unfold measure
  exact ((upper_embedding.integrable_map_iff.2 hu).add_measure
    (lower_embedding.integrable_map_iff.2 hl)).add_measure
      (integrable_finsetSum_measure.2 (fun q _ => integrable_dirac (by simp)))

theorem integral_branches (A : Finset τ) (F : FiniteSourceLabel τ → ℂ)
    (hF : Integrable F (measure A)) :
    (∫ q,F q ∂measure A)=(∫ t in Ioi (0 : ℝ),F (Sum.inl (Sum.inl t)))+
      (∫ t in Ioi (0 : ℝ),F (Sum.inl (Sum.inr t)))+∑ q∈A,F (Sum.inr q) := by
  unfold measure at hF ⊢
  rw [integral_add_measure hF.left_of_add_measure hF.right_of_add_measure,
    integral_add_measure hF.left_of_add_measure.left_of_add_measure hF.left_of_add_measure.right_of_add_measure,
    upper_embedding.integral_map F,lower_embedding.integral_map F,
    integral_finsetSum_measure (integrable_finsetSum_measure.1 hF.right_of_add_measure)]
  simp only [integral_dirac]

theorem lintegral_branches (A : Finset τ) (F : FiniteSourceLabel τ → ℝ≥0∞) :
    (∫⁻ q,F q ∂measure A)=(∫⁻ t in Ioi (0 : ℝ),F (Sum.inl (Sum.inl t)))+
      (∫⁻ t in Ioi (0 : ℝ),F (Sum.inl (Sum.inr t)))+∑ q∈A,F (Sum.inr q) := by
  unfold measure
  rw [lintegral_add_measure,lintegral_add_measure,upper_embedding.lintegral_map F,
    lower_embedding.lintegral_map F,lintegral_finsetSum_measure]
  simp only [lintegral_dirac]

end FiniteSource
#print axioms FiniteSource.integral_branches
end CatalanCore.Uniform.Decay.Machine.Lowner
