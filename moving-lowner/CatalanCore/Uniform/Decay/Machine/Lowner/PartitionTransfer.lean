module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PartitionTerms
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Decay.WeakGas CatalanCore.Decay.Confluent
open scoped BigOperators

theorem ordinary_partition_le_conf {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {ε : ℝ} (hε : 0 ≤ ε) (point : X → ℂ) (v w : X → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) (N : ℕ) (Λ : Finset X) :
    partitionZ (κ := Unit) (P := Unit) (X := fun _ => X) (fun _ => μ)
      (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => N) (fun _ => Λ) ≤
    partitionZConf (κ := Fin 1) (P := Fin 1) (X := fun _ => X) ε (fun _ => μ)
      (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => N)
      (fun _ => Λ) (fun _ => ∅) := by
  classical
  rw [ordinary_partition_eq_sum μ point v w N Λ]
  change _ ≤ ∑ T ∈ Fintype.piFinset (fun _ : Fin 1 =>
    (slotSites Λ ∅).powerset.filter (fun t => t.card ≤ N ∧ Nested t)),
    oneSpeciesConfTerm μ ε point v w N T
  let e : (Unit → Finset X) → (Fin 1 → Finset (X × Bool)) := fun A _ => falseSlots (A ())
  refine Finset.sum_le_sum_of_injOn e ?_ ?_ ?_ ?_
  · intro A hA B hB hAB
    have hh : A () = B () := falseSlots_injective (congrFun hAB 0)
    funext k
    simpa only [Subsingleton.elim k ()] using hh
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    have hA' := Fintype.mem_piFinset.mp hA ()
    obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hA'
    apply Fintype.mem_piFinset.mpr
    intro k
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (falseSlots_subset (Finset.mem_powerset.mp hsub)),
      by simpa only [e, falseSlots_card] using And.intro hcard (falseSlots_nested (A ()))⟩
  · intro A hA
    exact le_of_eq (falseSlots_term_eq μ ε point v w N (A ())).symm
  · intro T hT hnot
    exact oneSpeciesConfTerm_nonneg μ hε point v w hv hw N T

#print axioms ordinary_partition_le_conf
end CatalanCore.Uniform.Decay.Machine.Lowner
