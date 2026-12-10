module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactorBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.TimeReverse

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Polynomial

 theorem rational_factor_bounds_reversed (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (Alo ηlo Qhi gap ρ : ℚ) (hA : 0<Alo) (hη : 0<ηlo) (hQ : 0<Qhi) (hρ : 0<ρ)
    (hc : ρ*Qhi≤ηlo*gap) (hb : g.FactorBox Alo ηlo Qhi gap)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    (g.radicandLower Alo ηlo ρ : ℝ)≤‖(Coefficients.reversePolynomial (g.radicandPolynomial m)).eval (t : ℂ)‖ ∧
      (g.denominatorLower ηlo ρ : ℝ)≤‖(Coefficients.reversePolynomial (g.denominatorPolynomial m)).eval (t : ℂ)‖ := by
  have hs : 1-t∈Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  rw [Coefficients.reversePolynomial_eval,Coefficients.reversePolynomial_eval,
    radicandPolynomial_eval,denominatorPolynomial_eval]
  exact rational_factor_bounds g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hc hb hs

/-- The concrete old-band root uses directly constructed reversed coefficients.
This certificate preserves the geometric factor bounds and chosen K. -/
theorem chosen_scale_reversed (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hB : B.natDegree<L.numCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (lo hi : Fin L.parameterCount→ℚ)
    (hx : ∀i,(lo i : ℝ)≤Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) i ∧
      Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
        (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) i≤(hi i : ℝ))
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (hc : Coefficients.chosenBoxCheck L lo hi a d K=true) :
    let x := Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))
    let y := fun t=>g.radical m (1-t)/Coefficients.normalizer M
    (Coefficients.descriptor L M K).IsBranch x y ∧ (Coefficients.descriptor L M K).Bounded x y ∧
      (Coefficients.descriptor L M K).BoundedNear x := by
  dsimp only
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<gap ∧ 0<ρ ∧ ρ*Qhi≤ηlo*gap ∧
      4*a^2≤g.radicandLower Alo ηlo ρ ∧ 2*d≤g.denominatorLower ηlo ρ := by simpa [factorCheck] using hf
  obtain ⟨hA,hη,hQ,hgap,hρ,hprod,hr,hd⟩ := hf'
  have hreg0 := encoded_regular g h m hm L B M hR hD hM hs
  have hreg := Coefficients.Regular.encoded_time_reverse hR hB hD hreg0
  have hrl : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand
      (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
        (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) .radicand
      ((Coefficients.reversePolynomial_degree_le _).trans_lt hR)]
    have he : 4*(a : ℝ)^2≤(g.radicandLower Alo ηlo ρ : ℝ) := by exact_mod_cast hr
    exact he.trans (rational_factor_bounds_reversed g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).1
  have hdl : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator
      (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
        (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) .denominator
      ((Coefficients.reversePolynomial_degree_le _).trans_lt hD)]
    have he : 2*(d : ℝ)≤(g.denominatorLower ηlo ρ : ℝ) := by exact_mod_cast hd
    exact he.trans (rational_factor_bounds_reversed g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).2
  have hK : 0<K := (Coefficients.amplitudeCheck_sound _ _ _ _ hc).2.2.1
  exact ⟨hreg.isBranch K (ne_of_gt hK),hreg.bounded_chosenBox lo hi a d K hc hx hrl hdl⟩

#print axioms chosen_scale_reversed
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
