module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PiReplacementFinite
import all CatalanCore.Uniform.Decay.Class.ClassDB1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.AtomMixture
open MeasureTheory
open scoped ENNReal BigOperators

 theorem pi_smul_coordinates {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, SigmaFinite (μ i)]
    (w : I → ℝ≥0∞) (hw : ∀ i,w i≠∞) :
    Measure.pi (fun i=>w i • μ i) = (∏ i,w i) • Measure.pi μ := by
  letI (i : I) : SigmaFinite (w i • μ i) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _=>hw i)
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply,smul_eq_mul,Measure.pi_pi _ s]
  rw [Finset.prod_mul_distrib]

 theorem assignment_bound {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [SigmaFinite μ] (B : Finset X) (w : X → ℝ≥0∞)
    (hw : ∀ a∈B,w a≠∞) (C : ℝ≥0∞) (hC1 : 1≤C) (hC : C≠∞)
    (F : (I → X) → ℝ≥0∞) (hF : Measurable F)
    (hcollision : ∀ q i j a, i≠j → a∈B → q i=a → q j=a → F q=0)
    (hpoint : ∀ a∈B,∀ i q,w a*F (Function.update q i a) ≤
      C*∫⁻ x,F (Function.update q i x) ∂μ)
    (A : Finset I) (b : I → X) (hb : ∀ i∈A,b i∈B) :
    (∏ i∈A,w (b i))*(∫⁻ q,F q ∂Measure.pi (fun i=>if i∈A then Measure.dirac (b i) else μ)) ≤
      C^B.card*∫⁻ q,F q ∂Measure.pi (fun _ : I=>μ) := by
  classical
  let ν (i : I) := if i∈A then Measure.dirac (b i) else μ
  letI (i : I) : SigmaFinite (ν i) := by dsimp [ν];split <;> infer_instance
  by_cases hinj : Function.Injective (fun i : A=>b i)
  · have hcard : A.card≤B.card := by
      exact Finset.card_le_card_of_injOn b hb (by
        intro i hi j hj he
        exact congrArg Subtype.val (hinj (show b (⟨i,hi⟩:A)=b (⟨j,hj⟩:A) from he)))
    let W : I → ℝ≥0∞ := fun i=>if i∈A then w (b i) else 1
    have hW (i : I) : W i≠∞ := by
      dsimp [W];split_ifs with hi
      · exact hw _ (hb i hi)
      · exact ENNReal.one_ne_top
    have hrep := lintegral_pi_replace_finset_le ν (fun _=>μ) A b W hW C hC F hF
      (fun i hi=>by simp [ν,hi]) (by
        intro i hi q
        simpa only [W,if_pos hi] using hpoint (b i) (hb i hi) i q)
    have he : replaceMeasures ν (fun _=>μ) A = (fun _ : I=>μ) := by
      funext i
      by_cases hi : i∈A <;> simp [replaceMeasures,ν,hi]
    rw [he] at hrep
    have hp : (∏ i∈A,W i) = ∏ i∈A,w (b i) := Finset.prod_congr rfl (by intro i hi;simp [W,hi])
    rw [hp] at hrep
    exact hrep.trans (mul_le_mul (pow_le_pow_right₀ hC1 hcard) le_rfl bot_le bot_le)
  · obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hinj
    have hae (i : A) : ∀ᵐ q ∂Measure.pi ν,q i=b i := by
      have hi : ∀ᵐ x ∂ν i,x=b i := by simp [ν,i.2]
      exact Measure.tendsto_eval_ae_ae.eventually hi
    have hz : (∫⁻ q,F q ∂Measure.pi ν)=0 := lintegral_eq_zero_of_ae_eq_zero (by
      filter_upwards [hae i,hae j] with q hi hj
      exact hcollision q i j (b i) (fun h=>hne (Subtype.ext h)) (hb i i.2) hi (hj.trans he.symm))
    change (∏ i∈A,w (b i))*(∫⁻ q,F q ∂Measure.pi ν)≤_
    rw [hz,mul_zero]
    exact bot_le

#print axioms assignment_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.AtomMixture

