module
public import CatalanCore.Uniform.Decay.Machine.Lowner.OrdinarySlots
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Decay.WeakGas CatalanCore.Decay.Confluent
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

noncomputable def oneSpeciesTerm {X : Type} [MeasurableSpace X] (μ : Measure X)
    (point : X → ℂ) (v w : X → ℝ) (N : ℕ) (S : Finset X) : ℝ := by
  classical
  exact (∏ a ∈ S, w a) * ∫ u : Fin (N - S.card) → X, (∏ i, v (u i)) *
    interaction (fun (_ : Unit) (_ : Fin (N - S.card) ⊕ S) => (1 : ℝ))
      (fun _ => point ∘ Sum.elim u Subtype.val) ∂(Measure.pi fun _ => μ)

noncomputable def oneSpeciesConfTerm {X : Type} [MeasurableSpace X] (μ : Measure X)
    (ε : ℝ) (point : X → ℂ) (v w : X → ℝ) (N : ℕ)
    (T : Fin 1 → Finset (X × Bool)) : ℝ := by
  classical
  exact (∏ k, ∏ s ∈ T k, w s.1) *
    ∫ u : (∀ k, Fin (N - (T k).card) → X), (∏ k, ∏ l, v (u k l)) *
      interactionConf ε confC
        (fun (_ : Fin 1) (_ : PartC (fun _ : Fin 1 => X) (fun k => N - (T k).card) T) => (1 : ℝ))
        (fun _ a => point (ptOfC u a)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ)

theorem ordinary_partition_eq_sum {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (point : X → ℂ) (v w : X → ℝ) (N : ℕ) (Λ : Finset X) :
    partitionZ (κ := Unit) (P := Unit) (X := fun _ => X) (fun _ => μ)
      (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => N) (fun _ => Λ) =
    ∑ A ∈ Fintype.piFinset (fun _ : Unit => Λ.powerset.filter (fun s => s.card ≤ N)),
      oneSpeciesTerm μ point v w N (A ()) := by
  classical
  unfold partitionZ
  apply Finset.sum_congr rfl
  intro A hA
  have he : A = fun _ => A () := funext fun k => congrArg A (Subsingleton.elim _ _)
  rw [he]
  simp only [oneSpeciesTerm, Finset.univ_unique, Finset.prod_singleton]
  congr 1
  rw [← (measurePreserving_funUnique (Measure.pi fun _ : Fin (N - (A ()).card) => μ) Unit).integral_comp']
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [unit_partInteraction (A ()) point u]
  rfl

noncomputable def ordinaryIntegral {X : Type} [MeasurableSpace X] (μ : Measure X)
    (point : X → ℂ) (v : X → ℝ) (m : ℕ) (S : Finset X) : ℝ := by
  classical
  exact ∫ u : Fin m → X, (∏ i, v (u i)) *
    interaction (fun (_ : Unit) (_ : Fin m ⊕ S) => (1 : ℝ))
      (fun _ => point ∘ Sum.elim u Subtype.val) ∂(Measure.pi fun _ => μ)

noncomputable def falseSlotsIntegral {X : Type} [MeasurableSpace X] (μ : Measure X)
    (ε : ℝ) (point : X → ℂ) (v : X → ℝ) (m : ℕ) (S : Finset X) : ℝ := by
  classical
  exact ∫ u : Fin 1 → Fin m → X, (∏ i, v (u default i)) *
    interactionConf ε confC
      (fun (_ : Fin 1) (_ : PartC (fun _ : Fin 1 => X) (fun _ => m) (fun _ => falseSlots S)) => (1 : ℝ))
      (fun _ a => point (ptOfC u a)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ)

theorem falseSlotsIntegral_eq {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ε : ℝ) (point : X → ℂ) (v : X → ℝ) (m : ℕ) (S : Finset X) :
    falseSlotsIntegral μ ε point v m S = ordinaryIntegral μ point v m S := by
  classical
  unfold falseSlotsIntegral ordinaryIntegral
  rw [← (measurePreserving_funUnique (Measure.pi fun _ : Fin m => μ) (Fin 1)).integral_comp']
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [falsePart_interaction m S ε point u]
  rfl

theorem falseSlots_term_eq {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ε : ℝ) (point : X → ℂ) (v w : X → ℝ) (N : ℕ) (S : Finset X) :
    oneSpeciesConfTerm μ ε point v w N (fun _ => falseSlots S) =
      oneSpeciesTerm μ point v w N S := by
  classical
  have hw : ∏ s ∈ falseSlots S, w s.1 = ∏ s ∈ S, w s := by
    rw [falseSlots, Finset.prod_map]
    rfl
  simp only [oneSpeciesConfTerm, oneSpeciesTerm, Finset.univ_unique, Finset.prod_singleton]
  change (∏ s ∈ falseSlots S, w s.1) *
    falseSlotsIntegral μ ε point v (N - (falseSlots S).card) S =
    (∏ a ∈ S, w a) * ordinaryIntegral μ point v (N - S.card) S
  simp only [Finset.univ_unique, Finset.prod_singleton, falseSlots_card, hw,
    falseSlotsIntegral_eq]
theorem oneSpeciesConfTerm_nonneg {X : Type} [MeasurableSpace X] (μ : Measure X)
    {ε : ℝ} (hε : 0 ≤ ε) (point : X → ℂ) (v w : X → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) (N : ℕ) (T : Fin 1 → Finset (X × Bool)) :
    0 ≤ oneSpeciesConfTerm μ ε point v w N T := by
  classical
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun s _ => hw s.1)
    (integral_nonneg fun u => mul_nonneg
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hv _)
      (interactionConf_nonneg hε _ _ _))
end CatalanCore.Uniform.Decay.Machine.Lowner




