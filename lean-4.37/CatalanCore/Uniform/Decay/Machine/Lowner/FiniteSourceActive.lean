module
public import CatalanCore.Uniform.Decay.Machine.Lowner.FiniteSource
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FiniteSource
open MeasureTheory Set
variable {τ : Type*} [MeasurableSpace τ] [MeasurableSingletonClass τ]

def active (A : Finset τ) : FiniteSourceLabel τ → Prop :=
  Sum.elim (Sum.elim (fun t => 0<t) (fun t => 0<t)) (fun q => q∈A)

theorem measurableSet_active (A : Finset τ) : MeasurableSet {q | active A q} := by
  rw [measurableSet_sum_iff]
  refine ⟨measurableSet_sum_iff.mpr ⟨measurableSet_Ioi,measurableSet_Ioi⟩,?_⟩
  exact A.measurableSet

theorem ae_active (A : Finset τ) : ∀ᵐ q ∂measure A,active A q := by
  unfold measure
  rw [ae_add_measure_iff,ae_add_measure_iff,ae_finsetSum_measure_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [ae_map_iff upper_embedding.measurable.aemeasurable (measurableSet_active A)]
    exact ae_restrict_mem measurableSet_Ioi
  · rw [ae_map_iff lower_embedding.measurable.aemeasurable (measurableSet_active A)]
    exact ae_restrict_mem measurableSet_Ioi
  · intro q hq
    rw [ae_dirac_iff (measurableSet_active A)]
    exact hq

theorem ae_active_pi (A : Finset τ) (k : ℕ) :
    ∀ᵐ q : Fin k → FiniteSourceLabel τ ∂Measure.pi (fun _ => measure A),∀ i,active A (q i) :=
  Filter.eventually_all.mpr (fun i =>
    (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_active A))

theorem aemeasurable_branches (A : Finset τ) {Y : Type*} [MeasurableSpace Y]
    (F : FiniteSourceLabel τ → Y)
    (hu : AEMeasurable (fun t => F (Sum.inl (Sum.inl t))) (volume.restrict (Ioi 0)))
    (hl : AEMeasurable (fun t => F (Sum.inl (Sum.inr t))) (volume.restrict (Ioi 0))) :
    AEMeasurable F (measure A) := by
  classical
  have hatoms (B : Finset τ) : AEMeasurable F (∑ q∈B,Measure.dirac (Sum.inr q)) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert q B hq ih =>
      simpa only [Finset.sum_insert hq] using aemeasurable_dirac.add_measure ih
  unfold measure
  exact ((upper_embedding.aemeasurable_map_iff.mpr hu).add_measure
    (lower_embedding.aemeasurable_map_iff.mpr hl)).add_measure (hatoms A)

#print axioms ae_active_pi
end CatalanCore.Uniform.Decay.Machine.Lowner.FiniteSource
