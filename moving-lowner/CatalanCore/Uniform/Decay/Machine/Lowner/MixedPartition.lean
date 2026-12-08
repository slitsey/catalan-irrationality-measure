module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PartitionTransfer
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Decay.WeakGas CatalanCore.Decay.Confluent
open CatalanCore.Uniform.Decay.Class
open scoped ENNReal

theorem mixed_partition_le_conf {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) [SigmaFinite μ] (c : ℝ≥0∞) (hc : 1 ≤ c) (hcf : c ≠ ∞)
    {ε : ℝ} (hε : 0 ≤ ε) (point : X → ℂ) (v w : X → ℝ)
    (hp : Measurable point) (hmv : Measurable v) (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a)
    (Λ A S : Finset X) (hA : A ⊆ Λ) (hS : S ⊆ Λ) (hwv : ∀ a ∈ A, v a = w a)
    (hI : ∀ L : Finset X, L.card ≤ k+S.card →
      Integrable (unitGasTerm (k := k+S.card-L.card) point v w L) (Measure.pi fun _ => μ)) :
    (∫⁻ u : Fin k → X, ENNReal.ofReal (unitGasTerm point v w S u)
      ∂(Measure.pi fun _ => c • μ + ∑ a ∈ A, Measure.dirac a)) ≤
      ((A.card+1 : ℕ) : ℝ≥0∞)^k*c^k*ENNReal.ofReal
        (partitionZConf (κ := Fin 1) (P := Fin 1) (X := fun _ => X) ε (fun _ => μ)
          (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w)
          (fun _ => k+S.card) (fun _ => Λ) (fun _ => ∅)) := by
  apply (lintegral_unitGasTerm_mixed_le μ c hc hcf point v w hp hmv hv hw Λ A S hA hS hwv hI).trans
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (ordinary_partition_le_conf μ hε point v w hv hw (k+S.card) Λ)) (by positivity)

#print axioms mixed_partition_le_conf
end CatalanCore.Uniform.Decay.Machine.Lowner

