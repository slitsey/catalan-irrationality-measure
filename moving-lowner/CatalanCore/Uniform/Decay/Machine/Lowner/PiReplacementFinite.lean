module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PiReplacement
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory
open scoped ENNReal BigOperators

noncomputable def replaceMeasures {I : Type*} [DecidableEq I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i)) (B : Finset I) : ∀ i, Measure (X i) :=
  fun i => if i∈B then ν i else μ i

theorem lintegral_pi_replace_finset_le {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (B : Finset I) (a : ∀ i, X i) (w : I → ℝ≥0∞) (hw : ∀ i, w i≠∞)
    (C : ℝ≥0∞) (hC : C≠∞) (F : (∀ j, X j) → ℝ≥0∞) (hF : Measurable F)
    (ha : ∀ i∈B, μ i=Measure.dirac (a i))
    (hpoint : ∀ i∈B, ∀ q, w i*F (Function.update q i (a i)) ≤
      C*∫⁻ t, F (Function.update q i t) ∂ν i) :
    (∏ i∈B, w i)*(∫⁻ q, F q ∂Measure.pi μ) ≤
      C^B.card*∫⁻ q, F q ∂Measure.pi (replaceMeasures μ ν B) := by
  induction B using Finset.induction_on generalizing μ with
  | empty =>
    have he : replaceMeasures μ ν ∅=μ := by funext j; simp [replaceMeasures]
    rw [he]
    simp
  | @insert i B hi ih =>
    haveI (j : I) : SigmaFinite ((Function.update μ i (ν i)) j) := by
      by_cases hj : j=i
      · subst j; simpa only [Function.update_self] using (inferInstance : SigmaFinite (ν i))
      · simpa only [Function.update_of_ne hj] using (inferInstance : SigmaFinite (μ j))
    have h1 := lintegral_pi_replace_le μ i (a i) (ha i (Finset.mem_insert_self _ _))
      (ν i) F hF (w i) C (hw i) hC (hpoint i (Finset.mem_insert_self _ _))
    have hha : ∀ j∈B, (Function.update μ i (ν i)) j=Measure.dirac (a j) := by
      intro j hj
      have hji : j≠i := by intro he; subst j; exact hi hj
      rw [Function.update_of_ne hji]
      exact ha j (Finset.mem_insert_of_mem hj)
    have h2 := ih (Function.update μ i (ν i)) hha
      (fun j hj => hpoint j (Finset.mem_insert_of_mem hj))
    have he : replaceMeasures (Function.update μ i (ν i)) ν B = replaceMeasures μ ν (insert i B) := by
      funext j
      by_cases hj : j=i
      · subst j; simp [replaceMeasures,hi]
      · simp [replaceMeasures, hj, Function.update_of_ne hj]
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    calc
      _ = (∏ j∈B,w j)*(w i*(∫⁻ q,F q ∂Measure.pi μ)) := by ring
      _ ≤ (∏ j∈B,w j)*(C*(∫⁻ q,F q ∂Measure.pi (Function.update μ i (ν i)))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C*((∏ j∈B,w j)*(∫⁻ q,F q ∂Measure.pi (Function.update μ i (ν i)))) := by ring
      _ ≤ C*(C^B.card*∫⁻ q,F q ∂Measure.pi (replaceMeasures (Function.update μ i (ν i)) ν B)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [he]; ring

#print axioms lintegral_pi_replace_finset_le
end CatalanCore.Uniform.Decay.Machine.Lowner

