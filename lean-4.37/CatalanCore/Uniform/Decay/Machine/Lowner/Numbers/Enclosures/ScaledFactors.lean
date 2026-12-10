module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.ScaledCore
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open Set Complex Polynomial Integrals
theorem finite_raw_scale_data (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) 
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap) :
    Coefficients.Regular L M (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) (fun t=>g.radical m t/Coefficients.normalizer M) ∧
    (∀t∈Icc (0:ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖) ∧
    (∀t∈Icc (0:ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖) := by
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<gap ∧ 0<ρ ∧ ρ*Qhi≤ηlo*gap ∧
      4*a^2≤g.radicandLower Alo ηlo ρ ∧ 2*d≤g.denominatorLower ηlo ρ := by simpa [FiniteFactors.factorCheck] using hf
  obtain ⟨hA,hη,hQ,hgap,hρ,hprod,hr,hd⟩ := hf'
  have hreg := FiniteFactors.encoded_regular g h m hm L B M hR hD hM hs
  have hr' : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand (g.encoded m L B) t‖ := by
    intro t ht
    rw [FiniteFactors.encoded,Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .radicand hR]
    change _≤‖(g.radicandPolynomial m).eval (t : ℂ)‖
    rw [FiniteFactors.radicandPolynomial_eval]
    have hrr : 4*(a : ℝ)^2≤(g.radicandLower Alo ηlo ρ : ℝ) := by exact_mod_cast hr
    exact hrr.trans (FiniteFactors.rational_factor_bounds g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).1
  have hd' : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator (g.encoded m L B) t‖ := by
    intro t ht
    rw [FiniteFactors.encoded,Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .denominator hD]
    change _≤‖(g.denominatorPolynomial m).eval (t : ℂ)‖
    rw [FiniteFactors.denominatorPolynomial_eval]
    have hdd : 2*(d : ℝ)≤(g.denominatorLower ηlo ρ : ℝ) := by exact_mod_cast hd
    exact hdd.trans (FiniteFactors.rational_factor_bounds g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).2
  exact ⟨hreg,hr',hd'⟩

theorem reversed_raw_scale_data (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hB : B.natDegree<L.numCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap) :
    Coefficients.Regular L M (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m)) (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) (fun t=>g.radical m (1-t)/Coefficients.normalizer M) ∧
    (∀t∈Icc (0:ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m)) (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) t‖) ∧
    (∀t∈Icc (0:ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m)) (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) t‖) := by
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<gap ∧ 0<ρ ∧ ρ*Qhi≤ηlo*gap ∧
      4*a^2≤g.radicandLower Alo ηlo ρ ∧ 2*d≤g.denominatorLower ηlo ρ := by simpa [FiniteFactors.factorCheck] using hf
  obtain ⟨hA,hη,hQ,hgap,hρ,hprod,hr,hd⟩ := hf'
  have hreg0 := FiniteFactors.encoded_regular g h m hm L B M hR hD hM hs
  have hreg := Coefficients.Regular.encoded_time_reverse hR hB hD hreg0
  have hrl : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand
      (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
        (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) .radicand
      ((Coefficients.reversePolynomial_degree_le _).trans_lt hR)]
    have he : 4*(a : ℝ)^2≤(g.radicandLower Alo ηlo ρ : ℝ) := by exact_mod_cast hr
    exact he.trans (FiniteFactors.rational_factor_bounds_reversed g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).1
  have hdl : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator
      (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
        (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m))) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)) .denominator
      ((Coefficients.reversePolynomial_degree_le _).trans_lt hD)]
    have he : 2*(d : ℝ)≤(g.denominatorLower ηlo ρ : ℝ) := by exact_mod_cast hd
    exact he.trans (FiniteFactors.rational_factor_bounds_reversed g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).2
  exact ⟨hreg,hrl,hdl⟩

theorem infinity_raw_scale_data (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) 
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (hf : g.factorCheck Alo ηlo Qhi ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi) :
    Coefficients.Regular L M (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) (fun t=>g.radical m t/Coefficients.normalizer M) ∧
    (∀t∈Icc (0:ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖) ∧
    (∀t∈Icc (0:ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖) := by
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<ρ ∧ ρ*Qhi≤ηlo ∧
      4*a^2≤g.radicandLower Alo ρ ∧ 2*d≤g.denominatorLower ρ := by simpa [InfinityFactors.factorCheck] using hf
  obtain ⟨hA,hη,hQ,hρ,hprod,hr,hd⟩ := hf'
  have hreg := InfinityFactors.encoded_regular_layout g h m hm L B M hR hD hM hs
  have hr' : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand
      (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .radicand hR]
    change _≤‖(g.radicandPolynomial m).eval (t : ℂ)‖
    rw [InfinityFactors.radicandPolynomial_eval]
    have hrr : 4*(a : ℝ)^2≤(g.radicandLower Alo ρ : ℝ) := by exact_mod_cast hr
    exact hrr.trans (InfinityFactors.rational_factor_bounds g h m hm Alo ηlo Qhi ρ hA hη hQ hρ hprod hb ht).1
  have hd' : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator
      (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .denominator hD]
    change _≤‖(g.denominatorPolynomial m).eval (t : ℂ)‖
    rw [InfinityFactors.denominatorPolynomial_eval]
    have hdd : 2*(d : ℝ)≤(g.denominatorLower ρ : ℝ) := by exact_mod_cast hd
    exact hdd.trans (InfinityFactors.rational_factor_bounds g h m hm Alo ηlo Qhi ρ hA hη hQ hρ hprod hb ht).2
  exact ⟨hreg,hr',hd'⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
