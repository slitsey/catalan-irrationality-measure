module
public import CatalanCore.Uniform.Decay.Machine.Lowner.AtomMixture.Assignment
import all CatalanCore.Uniform.Decay.Class.ClassDB1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory
open scoped ENNReal BigOperators

/-- A bounded finite collection of colliding atoms costs only one replacement
factor per distinct atom, uniformly in the number of particle coordinates. -/
theorem lintegral_atom_mixture_le {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [SigmaFinite μ]
    (k : ℕ) (B : Finset X) (w : X → ℝ≥0∞) (hw : ∀ a∈B,w a≠∞)
    (C : ℝ≥0∞) (hC1 : 1≤C) (hC : C≠∞)
    (F : (Fin k → X) → ℝ≥0∞) (hF : Measurable F)
    (hcollision : ∀ q i j a, i≠j → a∈B → q i=a → q j=a → F q=0)
    (hpoint : ∀ a∈B,∀ i q,w a*F (Function.update q i a) ≤
      C*∫⁻ x,F (Function.update q i x) ∂μ) :
    (∫⁻ q,F q ∂Measure.pi (fun _ : Fin k=>μ+∑ a∈B,w a • Measure.dirac a)) ≤
      ((B.card+1:ℕ):ℝ≥0∞)^k*C^B.card*∫⁻ q,F q ∂Measure.pi (fun _ : Fin k=>μ) := by
  classical
  by_cases hB : B.Nonempty
  · obtain ⟨a₀,ha₀⟩ := hB
    let m : Option B → Measure X := fun a=>a.elim μ (fun a=>w a • Measure.dirac (a:X))
    letI (a : Option B) : SigmaFinite (m a) := by
      cases a with
      | none => dsimp [m];infer_instance
      | some a =>
        dsimp [m]
        rw [← withDensity_const]
        exact SigmaFinite.withDensity_of_ne_top' (fun _=>hw a a.2)
    have heq : Measure.sum m=μ+∑ a∈B,w a • Measure.dirac a := by
      rw [Measure.sum_fintype,Fintype.sum_option]
      change μ+(∑ a:B,w a • Measure.dirac (a:X))=_
      exact congrArg (μ+·) (Finset.sum_coe_sort B (fun a : X=>w a • Measure.dirac a))
    have hper (σ : Fin k → Option B) :
        (∫⁻ q,F q ∂Measure.pi (fun i=>m (σ i))) ≤
          C^B.card*∫⁻ q,F q ∂Measure.pi (fun _ : Fin k=>μ) := by
      let A : Finset (Fin k) := Finset.univ.filter (fun i=>(σ i).isSome)
      let b : Fin k → X := fun i=>(σ i).elim a₀ Subtype.val
      let ν (i : Fin k) : Measure X := if i∈A then Measure.dirac (b i) else μ
      let W : Fin k → ℝ≥0∞ := fun i=>if i∈A then w (b i) else 1
      have hb (i : Fin k) (hi : i∈A) : b i∈B := by
        have hs := (Finset.mem_filter.mp hi).2
        cases he : σ i with
        | none => simp [he] at hs
        | some a => simpa [b,he] using a.2
      letI (i : Fin k) : SigmaFinite (ν i) := by dsimp [ν];split <;> infer_instance
      have hW (i : Fin k) : W i≠∞ := by
        dsimp [W];split_ifs with hi
        · exact hw _ (hb i hi)
        · exact ENNReal.one_ne_top
      have hm (i : Fin k) : m (σ i)=W i • ν i := by
        cases he : σ i <;> simp [m,W,ν,A,b,he]
      have hp : (∏ i,W i)=∏ i∈A,w (b i) := by
        simp only [W]
        rw [Finset.prod_ite]
        simp
      simp_rw [hm]
      rw [AtomMixture.pi_smul_coordinates ν W hW,lintegral_smul_measure,hp]
      exact AtomMixture.assignment_bound μ B w hw C hC1 hC F hF hcollision hpoint A b hb
    rw [← heq,CatalanCore.Uniform.Decay.Class.pi_sum_components,lintegral_sum_measure F,tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin k → Option B,C^B.card*∫⁻ q,F q ∂Measure.pi (fun _ : Fin k=>μ) :=
        Finset.sum_le_sum (fun σ _=>hper σ)
      _ = _ := by simp [Fintype.card_fun,Fintype.card_option,nsmul_eq_mul,mul_assoc]
  · have he : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst B
    simp

#print axioms lintegral_atom_mixture_le
end CatalanCore.Uniform.Decay.Machine.Lowner

