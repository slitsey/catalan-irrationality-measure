module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.ScaledFactors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open Set Complex Polynomial Integrals
noncomputable def finite_chosen_evaluation_scaled (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) 
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (σ δ : ℚ) (hσ : 0<σ) (hδ : 0<δ)
    (lo hi : Fin L.parameterCount→ℚ) (hx : InBox lo hi (scaledParameters L (g.radicandPolynomial m) B (g.denominatorPolynomial m) σ δ))
    (hc : Coefficients.chosenBoxCheck L lo hi (a*σ) (d*δ) K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (Coefficients.descriptor L (SolveAux.scaledNormalizer σ M) K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (Coefficients.descriptor L (SolveAux.scaledNormalizer σ M) K)) (scaledParameters L (g.radicandPolynomial m) B (g.denominatorPolynomial m) σ δ) (fun t=>g.radical m t/Coefficients.normalizer M) := by
  obtain ⟨hreg,hr,hd⟩ := finite_raw_scale_data g h m hm L B M K Alo ηlo Qhi gap ρ a d hR hD hM hs hf hb
  exact scaled_chosen_evaluation L (g.radicandPolynomial m) B (g.denominatorPolynomial m) M K σ δ a d hσ hδ hR hD (fun t=>g.radical m t/Coefficients.normalizer M)
    hreg lo hi hx hr hd hc imaginary p J he
#print axioms finite_chosen_evaluation_scaled

noncomputable def finite_reversed_chosen_evaluation_scaled (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hB : B.natDegree<L.numCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (σ δ : ℚ) (hσ : 0<σ) (hδ : 0<δ)
    (lo hi : Fin L.parameterCount→ℚ) (hx : InBox lo hi (scaledParameters L (Coefficients.reversePolynomial (g.radicandPolynomial m)) (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) σ δ))
    (hc : Coefficients.chosenBoxCheck L lo hi (a*σ) (d*δ) K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (Coefficients.descriptor L (SolveAux.scaledNormalizer σ M) K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (Coefficients.descriptor L (SolveAux.scaledNormalizer σ M) K)) (scaledParameters L (Coefficients.reversePolynomial (g.radicandPolynomial m)) (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) σ δ) (fun t=>g.radical m (1-t)/Coefficients.normalizer M) := by
  obtain ⟨hreg,hr,hd⟩ := reversed_raw_scale_data g h m hm L B M K Alo ηlo Qhi gap ρ a d hR hB hD hM hs hf hb
  exact scaled_chosen_evaluation L (Coefficients.reversePolynomial (g.radicandPolynomial m)) (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) M K σ δ a d hσ hδ ((Coefficients.reversePolynomial_degree_le _).trans_lt hR) ((Coefficients.reversePolynomial_degree_le _).trans_lt hD) (fun t=>g.radical m (1-t)/Coefficients.normalizer M)
    hreg lo hi hx hr hd hc imaginary p J he
#print axioms finite_reversed_chosen_evaluation_scaled

noncomputable def infinity_chosen_evaluation_scaled (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) 
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (hf : g.factorCheck Alo ηlo Qhi ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi)
    (σ δ : ℚ) (hσ : 0<σ) (hδ : 0<δ)
    (lo hi : Fin L.parameterCount→ℚ) (hx : InBox lo hi (scaledParameters L (g.radicandPolynomial m) B (g.denominatorPolynomial m) σ δ))
    (hc : Coefficients.chosenBoxCheck L lo hi (a*σ) (d*δ) K=true)
    (imaginary : Bool) (p : Params) (J : ℚ×ℚ)
    (he : evaluate (componentDescriptor imaginary (Coefficients.descriptor L (SolveAux.scaledNormalizer σ M) K)) lo hi p=some J) :
    BoxEvaluation (componentDescriptor imaginary (Coefficients.descriptor L (SolveAux.scaledNormalizer σ M) K)) (scaledParameters L (g.radicandPolynomial m) B (g.denominatorPolynomial m) σ δ) (fun t=>g.radical m t/Coefficients.normalizer M) := by
  obtain ⟨hreg,hr,hd⟩ := infinity_raw_scale_data g h m hm L B M K Alo ηlo Qhi ρ a d hR hD hM hs hf hb
  exact scaled_chosen_evaluation L (g.radicandPolynomial m) B (g.denominatorPolynomial m) M K σ δ a d hσ hδ hR hD (fun t=>g.radical m t/Coefficients.normalizer M)
    hreg lo hi hx hr hd hc imaginary p J he
#print axioms infinity_chosen_evaluation_scaled

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
