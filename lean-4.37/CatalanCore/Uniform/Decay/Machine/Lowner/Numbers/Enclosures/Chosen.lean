module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactorBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactorBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.ChosenReverse
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open Set Complex Polynomial
open Integrals

def componentDescriptor {n : ℕ} (imaginary : Bool) (A : CurveIntegral n) : CurveIntegral n :=
  if imaginary then imagDescriptor A else A

def component_evaluation {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (y : ℝ → ℂ)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) (imaginary : Bool)
    (lo hi : Fin n → ℚ) (hx : InBox lo hi x) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary A) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary A) x y := by
  refine ⟨lo,hi,p,J,he,hx,?_,?_⟩
  · cases imaginary
    · exact hy
    · exact imagDescriptor_branch A x y hy
  · cases imaginary
    · exact hb
    · exact imagDescriptor_bounded A x y hb

/-- A fixed, checked K supplies both the actual marked branch and its bound.
The evaluator certificate may target either component independently. -/
noncomputable def finite_chosen_evaluation (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (lo hi : Fin L.parameterCount → ℚ) (hx : InBox lo hi (g.encoded m L B))
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (hc : Coefficients.chosenBoxCheck L lo hi a d K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (Coefficients.descriptor L M K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (Coefficients.descriptor L M K))
      (g.encoded m L B) (fun t => g.radical m t/Coefficients.normalizer M) := by
  have hh := g.chosen_scale_certificate h m hm L B M K Alo ηlo Qhi gap ρ a d hR hD hM hs lo hi hx hf hb hc
  exact component_evaluation _ _ _ hh.1 hh.2.1 imaginary lo hi hx p J he

noncomputable def finite_reversed_chosen_evaluation (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hB : B.natDegree<L.numCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (lo hi : Fin L.parameterCount → ℚ)
    (hx : InBox lo hi (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))))
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (hc : Coefficients.chosenBoxCheck L lo hi a d K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (Coefficients.descriptor L M K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (Coefficients.descriptor L M K))
      (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
        (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)))
      (fun t => g.radical m (1-t)/Coefficients.normalizer M) := by
  have hh := g.chosen_scale_reversed h m hm L B M K Alo ηlo Qhi gap ρ a d hR hB hD hM hs lo hi hx hf hb hc
  exact component_evaluation _ _ _ hh.1 hh.2.1 imaginary lo hi hx p J he

noncomputable def infinity_chosen_evaluation (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (lo hi : Fin L.parameterCount → ℚ)
    (hx : InBox lo hi (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)))
    (hf : g.factorCheck Alo ηlo Qhi ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi)
    (hc : Coefficients.chosenBoxCheck L lo hi a d K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (Coefficients.descriptor L M K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (Coefficients.descriptor L M K))
      (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m))
      (fun t => g.radical m t/Coefficients.normalizer M) := by
  have hh := g.chosen_scale_certificate h m hm L B M K Alo ηlo Qhi ρ a d hR hD hM hs lo hi hx hf hb hc
  exact component_evaluation _ _ _ hh.1 hh.2.1 imaginary lo hi hx p J he

#print axioms finite_chosen_evaluation
#print axioms finite_reversed_chosen_evaluation
#print axioms infinity_chosen_evaluation
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
