module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Reversed
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientRescale
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open Set Complex Polynomial MeasureTheory Integrals
open Coefficients
/-- Independent positive radical and denominator scales, including any extra
factor two in the compiler denominator convention. -/
noncomputable def scaledParameters (L : Layout) (R B D : Polynomial ℂ) (σ δ : ℚ) :=
  encode L (C ((σ : ℂ)^2)*R) (C ((σ : ℂ)*δ)*B) (C (δ : ℂ)*D)

theorem scaledParameters_block (L : Layout) (R B D : Polynomial ℂ) (σ δ : ℚ) (b : Block)
    (h : (polynomialBlock R B D b).natDegree<L.count b) (t : ℝ) :
    blockValue L b (scaledParameters L R B D σ δ) t=
      (match b with | .radicand => (σ : ℂ)^2 | .numerator => (σ : ℂ)*δ | .denominator => (δ : ℂ))*
        blockValue L b (encode L R B D) t := by
  cases b <;> rw [scaledParameters,blockValue_encode _ _ _ _ _ ((natDegree_C_mul_le _ _).trans_lt h),
    blockValue_encode _ _ _ _ _ h] <;> simp [polynomialBlock]

theorem regular_scaledParameters (L : Layout) (R B D : Polynomial ℂ) (M : ℚ×ℚ) (σ δ : ℚ)
    (hσ : σ≠0) (hδ : δ≠0)
    (hR : R.natDegree<L.radCount) (hD : D.natDegree<L.denCount) (y : ℝ→ℂ)
    (hr : Regular L M (encode L R B D) y) :
    Regular L (SolveAux.scaledNormalizer σ M) (scaledParameters L R B D σ δ) y := by
  have hs : (σ : ℂ)≠0 := by exact_mod_cast hσ
  have hd : (δ : ℂ)≠0 := by exact_mod_cast hδ
  refine ⟨?_,hr.continuous,?_,hr.nonzero,?_,hr.sheet⟩
  · rw [SolveAux.normalizer_scaled]
    exact mul_ne_zero hs hr.normalizer_ne
  · intro t ht
    rw [scaledParameters_block L R B D σ δ .radicand hR,SolveAux.normalizer_scaled,←hr.square t ht]
    ring
  · intro t ht
    rw [scaledParameters_block L R B D σ δ .denominator hD]
    exact mul_ne_zero hd (hr.denominator_ne t ht)

theorem scaledParameters_integrand (L : Layout) (R B D : Polynomial ℂ) (M : ℚ×ℚ)
    (K σ δ : ℚ) (hσ : σ≠0) (hδ : δ≠0)
    (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount) (y : ℝ→ℂ) (t : ℝ) :
    (descriptor L (SolveAux.scaledNormalizer σ M) K).integrand (scaledParameters L R B D σ δ) y t=
      (descriptor L M K).integrand (encode L R B D) y t :=
  SolveAux.descriptor_integrand_rescale L M K σ δ hσ hδ _ _
    (fun t=>by rw [scaledParameters_block L R B D σ δ .numerator hB])
    (fun t=>scaledParameters_block L R B D σ δ .denominator hD t) y t

theorem scaledParameters_integral (L : Layout) (R B D : Polynomial ℂ) (M : ℚ×ℚ)
    (K σ δ : ℚ) (hσ : σ≠0) (hδ : δ≠0)
    (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount) (y : ℝ→ℂ) :
    (∫t in Ioo (0:ℝ) 1,(descriptor L (SolveAux.scaledNormalizer σ M) K).integrand
      (scaledParameters L R B D σ δ) y t)=
    ∫t in Ioo (0:ℝ) 1,(descriptor L M K).integrand (encode L R B D) y t := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact scaledParameters_integrand L R B D M K σ δ hσ hδ hB hD y t

noncomputable def scaled_chosen_evaluation (L : Layout) (R B D : Polynomial ℂ) (M : ℚ×ℚ)
    (K σ δ a d : ℚ) (hσ : 0<σ) (hδ : 0<δ)
    (hR : R.natDegree<L.radCount) (hD : D.natDegree<L.denCount) (y : ℝ→ℂ)
    (hr : Regular L M (encode L R B D) y)
    (lo hi : Fin L.parameterCount→ℚ) (hx : InBox lo hi (scaledParameters L R B D σ δ))
    (ha : ∀t∈Icc (0:ℝ) 1,4*(a : ℝ)^2≤‖blockValue L .radicand (encode L R B D) t‖)
    (hd : ∀t∈Icc (0:ℝ) 1,2*(d : ℝ)≤‖blockValue L .denominator (encode L R B D) t‖)
    (hc : chosenBoxCheck L lo hi (a*σ) (d*δ) K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (descriptor L (SolveAux.scaledNormalizer σ M) K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (descriptor L (SolveAux.scaledNormalizer σ M) K))
      (scaledParameters L R B D σ δ) y := by
  have hreg := regular_scaledParameters L R B D M σ δ (ne_of_gt hσ) (ne_of_gt hδ) hR hD y hr
  have hs : 0<(σ : ℝ) := by exact_mod_cast hσ
  have ht : 0<(δ : ℝ) := by exact_mod_cast hδ
  have hRs : ∀t∈Icc (0:ℝ) 1,4*((a*σ : ℚ) : ℝ)^2≤‖blockValue L .radicand (scaledParameters L R B D σ δ) t‖ := by
    intro t hti
    rw [scaledParameters_block L R B D σ δ .radicand hR,norm_mul,norm_pow,
      Complex.norm_ratCast,abs_of_pos hs]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (ha t hti) (sq_nonneg (σ : ℝ))]
  have hDs : ∀t∈Icc (0:ℝ) 1,2*((d*δ : ℚ) : ℝ)≤‖blockValue L .denominator (scaledParameters L R B D σ δ) t‖ := by
    intro t hti
    rw [scaledParameters_block L R B D σ δ .denominator hD,norm_mul,
      Complex.norm_ratCast,abs_of_pos ht]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (hd t hti) ht.le]
  have hK : 0<K := (amplitudeCheck_sound _ _ _ _ hc).2.2.1
  have hb := hreg.bounded_chosenBox lo hi (a*σ) (d*δ) K hc hx hRs hDs
  exact component_evaluation _ _ _ (hreg.isBranch K (ne_of_gt hK)) hb.1 imaginary lo hi hx p J he
#print axioms scaledParameters_integral
#print axioms scaled_chosen_evaluation
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
