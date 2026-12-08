module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.OneVariable
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open MeasureTheory Function Finset
open scoped ENNReal BigOperators

 theorem lintegral_peel_coordinate {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (F : (ι → X) → ℝ≥0∞) (hF : Measurable F) (i : ι) (u : ι → X) :
    (∫⁻ v,F v ∂Measure.pi (fun _ : ι=>μ))=
      lmarginal (fun _ : ι=>μ) (Finset.univ.erase i)
        (fun v=>∫⁻ x,F (Function.update v i x) ∂μ) u := by
  have he := congrFun (lmarginal_erase' (μ:=fun _ : ι=>μ) F hF (Finset.mem_univ i)) u
  simpa only [lmarginal_univ] using he

/-- Removing one coordinate weight needs a conditional bound for that coordinate
only; every other particle and all its weights remain fixed. -/
theorem coordinate_weight_remove {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [SigmaFinite μ]
    (F : (ι → X) → ℝ≥0∞) (hF : Measurable F) (w : X → ℝ≥0∞) (hw : Measurable w)
    (B : ℝ≥0∞) (hB : B≠∞) (A : Finset ι) (i : ι) (hi : i∈A)
    (hcond : ∀ u : ι → X,(∫⁻ x,F (Function.update u i x)*w x ∂μ)≤
      B*∫⁻ x,F (Function.update u i x) ∂μ) :
    (∫⁻ u,F u*(∏ j ∈ A,w (u j)) ∂Measure.pi (fun _ : ι=>μ))≤
      B*(∫⁻ u,F u*(∏ j ∈ A.erase i,w (u j)) ∂Measure.pi (fun _ : ι=>μ)) := by
  classical
  let u₀ : ι → X := fun _=>Classical.choice ‹Nonempty X›
  let H (S : Finset ι) (u : ι → X) := F u*∏ j ∈ S,w (u j)
  have hH (S : Finset ι) : Measurable (H S) := by
    exact hF.mul (Finset.measurable_prod _ (fun j _=>hw.comp (measurable_pi_apply j)))
  have hpoint (u : ι → X) :
      (∫⁻ x,H A (Function.update u i x) ∂μ)≤
        B*∫⁻ x,H (A.erase i) (Function.update u i x) ∂μ := by
    let W := ∏ j ∈ A.erase i,w (u j)
    have he (x : X) : (∏ j ∈ A.erase i,w (Function.update u i x j))=W := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hleft (x : X) : H A (Function.update u i x)=
        (F (Function.update u i x)*w x)*W := by
      dsimp only [H]
      rw [← Finset.prod_erase_mul _ _ hi,he,Function.update_self]
      ac_rfl
    have hright (x : X) : H (A.erase i) (Function.update u i x)=F (Function.update u i x)*W := by
      dsimp only [H]
      rw [he]
    simp_rw [hleft,hright]
    have hFu : Measurable (fun x=>F (Function.update u i x)) := hF.comp (measurable_update u)
    have hFw : Measurable (fun x=>F (Function.update u i x)*w x) := hFu.mul hw
    rw [lintegral_mul_const W hFw,lintegral_mul_const W hFu]
    simpa only [mul_assoc] using mul_le_mul (hcond u) (le_refl W) bot_le bot_le
  rw [lintegral_peel_coordinate μ (H A) (hH A) i u₀,
    lintegral_peel_coordinate μ (H (A.erase i)) (hH (A.erase i)) i u₀]
  have hh := lmarginal_mono (μ:=fun _ : ι=>μ) (s:=Finset.univ.erase i) hpoint u₀
  apply hh.trans_eq
  exact lintegral_const_mul' B _ hB

/-- Tonelli iteration of uniform conditional bounds. The result remains valid
for infinite integrals and requires no division by a possibly zero normalizer. -/
theorem product_weight_remove {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [SigmaFinite μ]
    (F : (ι → X) → ℝ≥0∞) (hF : Measurable F) (w : X → ℝ≥0∞) (hw : Measurable w)
    (B : ℝ≥0∞) (hB : B≠∞)
    (hcond : ∀ i : ι,∀ u : ι → X,(∫⁻ x,F (Function.update u i x)*w x ∂μ)≤
      B*∫⁻ x,F (Function.update u i x) ∂μ) :
    (∫⁻ u,F u*(∏ j,w (u j)) ∂Measure.pi (fun _ : ι=>μ))≤
      B^(Fintype.card ι)*(∫⁻ u,F u ∂Measure.pi (fun _ : ι=>μ)) := by
  have haux (A : Finset ι) :
      (∫⁻ u,F u*(∏ j ∈ A,w (u j)) ∂Measure.pi (fun _ : ι=>μ))≤
        B^A.card*(∫⁻ u,F u ∂Measure.pi (fun _ : ι=>μ)) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      have hh := coordinate_weight_remove μ F hF w hw B hB (insert i A) i (mem_insert_self _ _) (hcond i)
      simp only [erase_insert hi] at hh
      apply hh.trans
      have hm := mul_le_mul (le_refl B) ih bot_le bot_le
      simpa only [card_insert_of_notMem hi,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hm
  simpa only [card_univ] using haux Finset.univ

#print axioms product_weight_remove
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor




